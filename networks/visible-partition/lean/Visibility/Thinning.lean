module
public import Visibility.Recovery
public import Visibility.Mixture

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

open scoped Classical in
def push (p : FiniteLaw X) (f : X → Y) : FiniteLaw Y where
  weight y := p.expect fun x => if f x = y then 1 else 0
  nonneg y := expect_nonneg _ fun _ => by split <;> norm_num
  total := by
    rw [← expect_fintype_sum]
    simp

open scoped Classical in
theorem push_mean (p : FiniteLaw X) (f : X → Y) (g : Y → ℝ) :
    (push p f).expect g = p.expect (fun x => g (f x)) := by
  change (∑ y, (p.expect fun x => if f x = y then 1 else 0) * g y) = _
  simp only [← expect_mul_right,← expect_fintype_sum,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

theorem push_product (p : I → FiniteLaw X) (f : I → X → Y) :
    push (FiniteLaw.pi p) (fun x i => f i (x i)) =
      FiniteLaw.pi fun i => push (p i) (f i) := by
  classical
  apply weights_ext
  intro y
  have he (x : I → X) : (if (fun i => f i (x i)) = y then (1:ℝ) else 0) =
      ∏ i, if f i (x i) = y i then 1 else 0 := by
    by_cases h : (fun i => f i (x i)) = y
    · subst y; simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right_iff.mpr (fun e => (h e).elim),
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  refine Eq.trans ?_ (expect_pi_product p (fun i b => if f i b = y i then 1 else 0))
  apply expect_congr
  intro x
  rw [← he]
  split <;> simp_all only

def mask (r : ℝ) (I : Type*) [Fintype I] [DecidableEq I] :=
  toss (fun _ : I => r)

def keep (g m : I → Bool) := fun i => g i && m i

theorem coin_and {r p : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coin p).output (fun b => push (coin r) (fun c => b && c)) = coin (r*p) := by
  have hrp : r*p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 hp.1,(mul_le_of_le_one_left hp.1 hr.2).trans hp.2⟩
  apply weights_ext
  intro b
  simp only [output,push,coin_mean hp,coin_mean hr]
  cases b <;> simp [coin,clip_eq hrp.1 hrp.2] <;> ring

theorem mask_mean {r : ℝ} {p : I → ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : (I → Bool) → ℝ) :
    (toss p).expect (fun g => (mask r I).expect (fun m => f (keep g m))) =
      (toss fun i => r*p i).expect f := by
  let K := fun (_ : I) (b : Bool) => push (coin r) (fun c => b && c)
  have he (g : I → Bool) : (mask r I).expect (fun m => f (keep g m)) =
      (FiniteLaw.pi fun i => K i (g i)).expect f := by
    rw [← push_mean (mask r I) (keep g) f]
    unfold keep mask toss K
    rw [push_product (fun _ : I => coin r) (fun i b => g i && b)]
  simp only [he]
  rw [toss,expect_iterated _ K]
  simp only [K,coin_and hr (hp _),toss]

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {s t : ℝ}

theorem eventually_valid (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Labels n L, ∀ e, M.rate t x e ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨b,_,hb⟩ := M.bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t*b)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn' x e
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  exact ⟨div_nonneg (mul_nonneg ht (M.positive _ _).le) hn0.le,
    (div_le_one hn0).mpr ((mul_le_mul_of_nonneg_left (hb _ _) ht).trans hn)⟩

theorem thinning (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Sample n L → ℝ,
    (M.joint n s).expect f = (mask (s/t) (Edge n)).expect fun y =>
      (M.joint n t).expect fun z => f (z.1,keep z.2 y) := by
  have hr : s/t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs ht.le,(div_le_one ht).mpr hst⟩
  filter_upwards [M.eventually_valid ht.le] with n hn f
  rw [swap_expect (mask _ _) (M.joint n t),Model.joint,Model.joint,expect_bind,expect_bind]
  apply expect_congr
  intro x
  have he : (fun e => s/t*M.rate t x e) = M.rate s x := by
    funext e
    unfold Model.rate
    field_simp
  have h := mask_mean hr (hn x) (fun g => f (x,g))
  rw [he] at h
  exact h.symm

theorem opt_mono (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) (f : L → ℝ) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, M.opt s f ε n ≤ M.opt t f ε n := by
  filter_upwards [M.thinning hs ht hst] with n hn
  rw [opt,wins,prob,hn]
  apply le_trans _ ((mask (s/t) (Edge n)).expect_const _).le
  apply expect_mono
  intro y
  exact M.wins_le t f ε (fun g => M.best s f ε n (keep g y))

theorem high_mono (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) {f : L → ℝ}
    (h : M.High s f) : M.High t f := by
  obtain ⟨ε,hε,he⟩ := (M.high_iff s f).mp h
  exact (M.high_iff t f).mpr ⟨ε,hε,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    he tendsto_const_nhds (M.opt_mono hs ht hst f ε) (Eventually.of_forall (M.opt_le t f ε))⟩

theorem mean_mono (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t) {f : L → ℝ}
    (h : M.Mean s f) : M.Mean t f := by
  obtain ⟨a,ha,h⟩ := (M.mean_iff s f).mp h
  refine (M.mean_iff t f).mpr ⟨a,ha,?_⟩
  intro ε hε he
  obtain ⟨b,hb,h⟩ := h ε hε he
  refine ⟨b,hb,?_⟩
  filter_upwards [h,M.opt_mono hs ht hst f ε] with n hn hn'
  exact hn.trans hn'

end SBM
end Visibility

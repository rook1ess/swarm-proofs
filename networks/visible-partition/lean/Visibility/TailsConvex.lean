module
public import Visibility.TailsChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The value of a convex functional at the empirical law of the posteriors
exceeds its largest value over the best steady laws only with an exponentially
small probability. -/

set_option linter.unusedSectionVars false

namespace Tails
open MeasureTheory Real Pin Side MarkFlow Visibility.Star
open ReplicaMetric (costTest)
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L]

section jensen
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem message_jensen (K : X → FiniteLaw Y) (P : FiniteLaw X) (w : X → L) {f : Msg L → ℝ}
    (hf : Supported f) : f (Pin.message P w) ≤
      (P.output K).expect fun y => f (Pin.message (P.posterior K y) w) := by
  obtain ⟨c,he,hl⟩ := hf.2 (Pin.message P w)
  rw [← he,msg_sum,← P.replica_marginal K]
  refine expect_mono _ fun y => ?_
  rw [← msg_sum]
  exact hl _

/-- More data raise the mean of a convex functional. -/
theorem emp_jensen {n : ℕ} [NeZero n] (K : Labels n L → FiniteLaw Y)
    (P : FiniteLaw (Labels n L)) {f : C(Msg L,ℝ)} (hf : Supported f) :
    eval f (SBM.emp P) ≤ condition K (fun Q => eval f (SBM.emp Q)) P := by
  have h (Q : FiniteLaw (Labels n L)) : eval f (SBM.emp Q) =
      (uniform (Fin n)).expect fun i => f (Pin.message Q (SBM.labelsAt n i)) :=
    empirical_eval _ _ _ f.continuous
  rw [condition]
  simp only [h]
  rw [swap_expect]
  exact expect_mono _ fun i => message_jensen K P _ hf

end jensen

section mean
variable {Ω : Type*} [Fintype Ω]

/-- A law seen through a weight. -/
def reweigh (p : FiniteLaw Ω) (g : Ω → ℝ) (hg : ∀ z, 0 ≤ g z) (ha : 0 < p.expect g) :
    FiniteLaw Ω where
  weight z := p.weight z*g z/p.expect g
  nonneg z := div_nonneg (mul_nonneg (p.nonneg z) (hg z)) ha.le
  total := by rw [← Finset.sum_div]; exact div_self ha.ne'

theorem reweigh_expect (p : FiniteLaw Ω) (g : Ω → ℝ) (hg : ∀ z, 0 ≤ g z) (ha : 0 < p.expect g)
    (f : Ω → ℝ) : p.expect g*(reweigh p g hg ha).expect f = p.expect fun z => g z*f z := by
  rw [expect,expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change p.expect g*(p.weight z*g z/p.expect g*f z) = _
  field_simp

end mean

section small
variable {Y : Type} [Fintype Y]

theorem convex_small (W : Side L Y) (M : SBM L) : W.ConvexTail M := by
  intro t ht f hf b hb
  obtain ⟨ε,hε,hm⟩ := best_margin W M ht.le f (c := b) fun x hx => hb x hx.1 hx.2
  obtain ⟨r,hr,hnear⟩ := near_best W M ht.le f hm
  obtain ⟨J,C,hC,hJ⟩ := finite_probes f (ε := ε/4) (by positivity)
  let κ := ε/(8*C*(J.card+1))
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨Z,_,E,hE,hT⟩ := locks M ht J hκ hr W
  choose! m hm' using hT
  obtain ⟨x,hx⟩ := (W.append E).best_exists M ht.le
  have hfx : eval f x.val < b-ε := hnear x (thin_best hE hx).1 (thin_best hE hx).2
  obtain ⟨η₁,hη₁,h₁⟩ := above_all (M := M) (t := t) (B := W.append E) J
    (F := fun H => costTest H) (c := fun H => m H+κ) fun H hH => (hm' H hH).2.1
  obtain ⟨η₂,hη₂,h₂⟩ := above_all (M := M) (t := t) (B := W.append E) J
    (F := fun H => -(costTest H)) (c := fun H => -(m H-κ)) fun H hH => (hm' H hH).2.2
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  obtain ⟨d,β,_,hβ,hw⟩ := M.two_sided_bound
  have hub (a i) := (hw a i).2
  filter_upwards [SBM.small_eventually ht hβ,h₁,h₂] with n hn p₁ p₂ _
  have hn₀ := hn.1
  have sm := hn.2
  let P := M.iid n
  let A := W.data M sm hub
  let K := A.append (E.column n)
  let R := (W.append E).data M sm hub
  let e : K.Iso R := W.layer M E sm hub
  let F := fun Q : FiniteLaw (Labels n L) => eval f (SBM.emp Q)
  let g₀ := fun z => hit (fun Q : FiniteLaw (Labels n L) => b ≤ F Q) (P.posterior A.kernel z)
  have hfull : W.fullEval M (n := n) t (hit fun Q => b ≤ eval f (SBM.emp Q)) =
      (P.output A.kernel).expect g₀ := W.data_graph M sm hub _
  rw [hfull]
  by_contra! hlt
  let O := P.output R.kernel
  let g := fun w => g₀ (e.e.symm w).1
  have hg (w) : g w ∈ Set.Icc (0:ℝ) 1 := hit_mem _ _
  have hge (z) : g (e.e z) = g₀ z.1 := by
    change g₀ (e.e.symm (e.e z)).1 = _
    rw [e.e.symm_apply_apply]
  have hmass : O.expect g = (P.output A.kernel).expect g₀ := by
    rw [← carry_mass e P g,expect_congr _ hge]
    exact split_first A (E.column n) P g₀
  rw [← hmass] at hlt
  have hpos : 0 < O.expect g := (exp_pos _).trans hlt
  have large {η : ℝ} (hη : min η₁ η₂ ≤ η) : exp (-(η*n)) ≤ O.expect g :=
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη hn₀.le))).trans hlt.le
  let τ := pooled (reweigh O g (fun w => (hg w).1) hpos) fun w =>
    SBM.emp (P.posterior R.kernel w)
  have ev (G : C(Msg L,ℝ)) : O.expect g*eval G τ =
      O.expect fun w => g w*eval G (SBM.emp (P.posterior R.kernel w)) := by
    rw [← reweigh_expect O g (fun w => (hg w).1) hpos]
    congr 1
    exact pooled_eval _ _ G.continuous
  have low : b ≤ eval f τ := by
    apply le_of_mul_le_mul_left _ hpos
    rw [ev,← carry e P g F]
    simp only [hge]
    change _ ≤ (P.output (A.append (E.column n)).kernel).expect _
    rw [split_expect,hmass,← expect_mul_right]
    refine expect_mono _ fun y => ?_
    have h₃ (z) : P.posterior K.kernel (y,z) =
        (P.posterior A.kernel y).posterior (E.column n).kernel z := A.split_post _ P (y,z)
    change g₀ y*b ≤ ((P.posterior A.kernel y).output (E.column n).kernel).expect
      fun z => g₀ y*F (P.posterior K.kernel (y,z))
    simp only [h₃,expect_mul_left]
    have h₄ : F (P.posterior A.kernel y) ≤ condition (E.column n).kernel F (P.posterior A.kernel y) :=
      emp_jensen _ _ hf
    have h₅ : g₀ y*b ≤ g₀ y*F (P.posterior A.kernel y) := by
      change hit _ _*b ≤ hit _ _*_
      unfold hit
      split
      · rename_i h₆
        simpa using h₆
      · simp
    exact h₅.trans (mul_le_mul_of_nonneg_left h₄ (hit_mem _ _).1)
  have near (H) (hH : H ∈ J) : |H.average τ-H.average x.val| ≤ 2*κ := by
    have b₁ := p₁ g hg (large (min_le_left _ _)) H hH
    have b₂ := p₂ g hg (large (min_le_right _ _)) H hH
    change O.expect (fun w => g w*eval (costTest H) (SBM.emp (P.posterior R.kernel w))) ≤
      O.expect g*(m H+κ) at b₁
    change O.expect (fun w => g w*eval (-(costTest H)) (SBM.emp (P.posterior R.kernel w))) ≤
      O.expect g*(-(m H-κ)) at b₂
    rw [← ev] at b₁ b₂
    have b₃ := le_of_mul_le_mul_left b₁ hpos
    have b₄ := le_of_mul_le_mul_left b₂ hpos
    rw [eval_neg] at b₄
    have b₅ := abs_le.mp ((hm' H hH).1 x hx)
    change H.average τ ≤ _ at b₃
    change -H.average τ ≤ _ at b₄
    rw [abs_le]
    constructor <;> linarith [b₅.1,b₅.2]
  have h₃ := hJ τ x.val
  have h₄ : ∑ H ∈ J, |H.average τ-H.average x.val| ≤ J.card*(2*κ) := by
    apply (Finset.sum_le_sum near).trans_eq
    rw [Finset.sum_const,nsmul_eq_mul]
  have h₅ : C*(J.card*(2*κ)) ≤ ε/4 := by
    have hq : (0:ℝ) ≤ J.card := Nat.cast_nonneg _
    have : C*(J.card*(2*κ)) = ε/4*(J.card/(J.card+1)) := by
      unfold κ
      field_simp
      ring
    rw [this]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]
    linarith
  have h₆ := (abs_le.mp h₃).2
  have h₇ := mul_le_mul_of_nonneg_left h₄ hC.le
  linarith

end small

section rename
variable {Y : Type v} [Fintype Y]

/-- The same channel with its outputs numbered. -/
def numbered (W : Side L Y) : Side L (Fin (Fintype.card Y)) where
  kernel a :=
    { weight := fun i => (W.kernel a).weight ((Fintype.equivFin Y).symm i)
      nonneg := fun _ => (W.kernel a).nonneg _
      total := ((Fintype.equivFin Y).symm.sum_comp (W.kernel a).weight).trans (W.kernel a).total }
  base :=
    { weight := fun i => W.base.weight ((Fintype.equivFin Y).symm i)
      nonneg := fun _ => W.base.nonneg _
      total := ((Fintype.equivFin Y).symm.sum_comp W.base.weight).trans W.base.total }
  positive _ _ := W.positive _ _
  full _ := W.full _

def numbered_iso (W : Side L Y) : W.Iso (numbered W) where
  e := Fintype.equivFin Y
  channel a y := congrArg (W.kernel a).weight ((Fintype.equivFin Y).symm_apply_apply y).symm
  base y := congrArg W.base.weight ((Fintype.equivFin Y).symm_apply_apply y).symm

end rename

end Tails

namespace Side
open Tails Visibility.Star
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] {Y : Type v} [Fintype Y]

/-- A convex functional of the empirical law of the posteriors exceeds its largest
value over the steady laws of maximal potential only with an exponentially small
probability. -/
theorem convex_tail (W : Side L Y) (M : SBM L) : W.ConvexTail M := by
  intro t ht f hf b hb
  let e := numbered_iso W
  obtain ⟨c,hc,h⟩ := convex_small (numbered W) M ht f hf b fun x hx hm => by
    have hx' : (numbered W).Best M ht.le x := ⟨hx,hm⟩
    have := e.symm.best hx'
    exact hb x this.1 this.2
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn _
  have he (F : Pin.Eval (Labels n L)) : W.fullEval M (n := n) t F =
      (numbered W).fullEval M (n := n) t F := (e.column n).condition_eq (M.iid n) _
  rw [he]
  exact hn

end Side
end Visibility

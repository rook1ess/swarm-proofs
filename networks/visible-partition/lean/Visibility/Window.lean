module
public import Visibility.Posterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- Densities within bounded root-n distance. -/
def Local (t : ℝ) (s : ℕ → ℝ) :=
  ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ) * (s n - t)^2 ≤ A

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ} {s : ℕ → ℝ} (f : L → ℝ)

theorem local_bound (ht : 0 < t) (hs : Local t s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Controls (M.joint n t) (M.joint n (s n)) C := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨b,hb,hu⟩ := M.bound
  refine ⟨Real.exp (2*A*b/t), Real.exp_pos _, ?_⟩
  filter_upwards [hA, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*t*b)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (A/t^2))] with n hn h1 h2
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h1
  have he : (s n - t)^2 < t^2 :=
    (mul_lt_mul_iff_right₀ hp).mp (hn.trans_lt ((div_lt_iff₀ (by positivity : 0 < t^2)).mp h2))
  have hh : |s n - t| < t := by rw [← sq_lt_sq₀ (abs_nonneg _) ht.le,sq_abs]; exact he
  have hh' := abs_lt.mp hh
  exact M.toModel.local_controls hp ht (by linarith) hu h1
    ((mul_le_mul_of_nonneg_right (by linarith : s n ≤ 2*t) hb.le).trans h1) hn

theorem local_opt (ht : 0 < t) (hs : Local t s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ ε : ℝ,
      M.opt (s n) f ε n ^ 2 ≤ C * M.opt t f ε n ∧
      (1 - M.opt (s n) f ε n)^2 ≤ C * (1 - M.opt t f ε n) := by
  obtain ⟨C,hC,h⟩ := M.local_bound ht hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn ε
  constructor
  · let x := M.best (s n) f ε n
    exact (hn _ (hit_mem fun z => ε < correlation f x z)).trans
      (mul_le_mul_of_nonneg_left (M.wins_le t f ε x) hC.le)
  · let x := M.best t f ε n
    apply le_trans (b := (1 - M.wins (s n) f ε x)^2)
    · exact pow_le_pow_left₀ (sub_nonneg.mpr (M.opt_le _ _ _ _))
        (sub_le_sub_left (M.wins_le _ _ _ x) 1) _
    change (1 - prob _ (fun z => ε < correlation f x z))^2 ≤
      C * (1 - prob _ (fun z => ε < correlation f x z))
    rw [← prob_compl,← prob_compl]
    exact hn _ (hit_mem _)

theorem local_lower (ht : 0 < t) (hs : Local t s) {ε b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, b ≤ M.opt (s n) f ε n) :
    ∃ c, 0 < c ∧ ∀ᶠ n in atTop, c ≤ M.opt t f ε n := by
  obtain ⟨C,hC,hc⟩ := M.local_opt f ht hs
  refine ⟨b^2/C, by positivity, ?_⟩
  filter_upwards [hc,h] with n hn h'
  rw [div_le_iff₀ hC,mul_comm]
  exact (pow_le_pow_left₀ hb.le h' 2).trans (hn ε).1

theorem local_upper (ht : 0 < t) (hs : Local t s) {ε b : ℝ} (hb : b < 1)
    (h : ∀ᶠ n in atTop, M.opt (s n) f ε n ≤ b) :
    ∃ c, c < 1 ∧ ∀ᶠ n in atTop, M.opt t f ε n ≤ c := by
  obtain ⟨C,hC,hc⟩ := M.local_opt f ht hs
  have hp := sub_pos.mpr hb
  refine ⟨1 - (1-b)^2/C, sub_lt_self _ (by positivity), ?_⟩
  filter_upwards [hc,h] with n hn h'
  rw [le_sub_comm,div_le_iff₀ hC,mul_comm]
  exact (pow_le_pow_left₀ hp.le (sub_le_sub_left h' 1) 2).trans (hn ε).2

theorem lower_of_overlap (ht : 0 < t) (hs : Local t s) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, b ≤ M.replicaOverlap (s n) f n) : M.Mean t f := by
  obtain ⟨B,hB,hf⟩ := bounded f
  rw [M.mean_iff]
  have hp : 0 < b/B := div_pos hb hB
  refine ⟨b/B/2,half_pos hp,fun ε hε ha => M.local_lower f ht hs
    (by positivity : 0 < (b/B/2)/B) ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨x,hx⟩ := M.replica_gain (s n) f hB hf n
  have he : b/B ≤ M.gain (s n) f x := (div_le_iff₀' hB).mpr (hn.trans hx)
  apply le_trans _ (M.wins_le _ _ _ x)
  rw [div_le_iff₀' hB]
  linarith [M.gain_wins (s n) f hε.le hB.le hf x]

theorem upper_of_overlap (ht : 0 < t) (hs : Local t s) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, M.replicaOverlap (s n) f n ≤ (ε/2)^2) :
    limsup (M.opt t f ε) atTop < 1 := by
  have ho : ∀ᶠ n in atTop, M.opt (s n) f ε n ≤ 1/2 := by
    filter_upwards [h] with n hn
    let x := M.best (s n) f ε n
    have he := (M.gain_replica (s n) f x).trans hn
    have hm : |M.gain (s n) f x| ≤ ε/2 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (half_pos hε).le,sq_abs]
      exact he
    have hw := (M.wins_gain (s n) f ε x).trans (le_abs_self _ |>.trans hm)
    change M.wins (s n) f ε x ≤ _
    apply (mul_le_mul_iff_right₀ hε).mp
    linarith
  obtain ⟨c,hc,hc'⟩ := M.local_upper f ht hs (by norm_num : (1:ℝ)/2 < 1) ho
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le _ (M.opt_nonneg t f ε)) hc').trans_lt hc

def Intermediate (t : ℝ) (f : L → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ ε, 0 < ε → ε ≤ a →
    0 < liminf (M.opt t f ε) atTop ∧ limsup (M.opt t f ε) atTop < 1

/-- The two window estimates are explicit premises. No assumption of convergence
of optimal success probabilities is needed. -/
theorem intermediate_of_windows (ht : 0 < t)
    (hlo : ∃ s, Local t s ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ M.replicaOverlap (s n) f n)
    (hhi : ∀ δ : ℝ, 0 < δ → ∃ s, Local t s ∧ ∀ᶠ n in atTop, M.replicaOverlap (s n) f n ≤ δ) :
    M.Intermediate t f := by
  obtain ⟨s,hs,b,hb,h⟩ := hlo
  obtain ⟨a,ha,he⟩ := (M.mean_iff t f).mp (M.lower_of_overlap f ht hs hb h)
  refine ⟨a,ha,fun ε hε ha' => ?_⟩
  obtain ⟨c,hc,hc'⟩ := he ε hε ha'
  obtain ⟨r,hr,hr'⟩ := hhi ((ε/2)^2) (by positivity)
  exact ⟨hc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le _ (M.opt_le t f ε)) hc'),
    M.upper_of_overlap f ht hr hε hr'⟩

end SBM
end Visibility

module
public import Visibility.StarBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A Y : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A] [Fintype Y]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X) (K : X → FiniteLaw Y)

theorem sample_sum {J : Type*} (s : Finset J) {m : ℕ} (hm : 0 < m) (F : J → Eval X) :
    sample p V P K m (fun Q => ∑ j ∈ s, F j Q) = ∑ j ∈ s, sample p V P K m (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sample_const p V P K hm]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,sample_add,ih]

theorem sample_abs {m : ℕ} (F : Eval X) :
    |sample p V P K m F| ≤ sample p V P K m (fun Q => |F Q|) := by
  apply abs_le'.mpr
  refine ⟨sample_mono p V P K _ (fun _ => le_abs_self _),?_⟩
  have h := sample_mono p V P K m
    (F := fun Q => -1 * F Q) (G := fun Q => |F Q|) (fun Q => by simpa using neg_le_abs (F Q))
  rw [sample_mul,neg_one_mul] at h
  exact h

end Pin

namespace SBM
open Pin Visibility.Star Astra.Binary Real
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n m : ℕ} [NeZero n] (M : SBM L) {t b c : ℝ}

def gapTotal (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  ∑ a, M.listGap t a k Q

theorem gap_nonneg (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    0 ≤ M.gapTotal t k Q :=
  Finset.sum_nonneg fun _ _ => expect_nonneg _ fun _ => abs_nonneg _

theorem gap_bound (sm : Small (t/n) b) (hu : ∀ a d, M.kernel a d ≤ b)
    (hm : 0 < m) (k : ℕ) (K : Labels n L → FiniteLaw Y) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.gapTotal t k) ≤
      exp t * (4*b)^k * cavityError t b (Fintype.card L) m n := by
  have ht : 0 < t := by
    simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  unfold gapTotal
  rw [Pin.sample_sum _ _ _ _ _ hm]
  apply (Finset.sum_le_sum fun a _ => M.list_forecast sm hu hm a k K).trans
  rw [← Finset.sum_mul,M.prior.total,one_mul]
  exact star_bound (L := L) ht.le sm.hpos.le m n k

/-- Average joint error over all degrees and proposed root labels, for
any observation channel on the old independent labels. -/
theorem weighted_gap (sm : Small (t/n) b) (hu : ∀ a d, M.kernel a d ≤ b)
    (hc : 0 ≤ c) (hm : 0 < m) (K : Labels n L → FiniteLaw Y) :
    let e := fun k => pois t k * c^k *
      sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.gapTotal t k)
    Summable e ∧ ∑' k, e k ≤ exp (t*c*4*b) * cavityError t b (Fintype.card L) m n := by
  intro e
  have ht : 0 < t := by
    simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  have h (k : ℕ) : 0 ≤ pois t k * c^k := mul_nonneg (pois_nonneg ht.le _) (pow_nonneg hc _)
  have hp (k) : 0 ≤ e k := by
    refine mul_nonneg (h _) ?_
    rw [← Pin.sample_const (uniform (Fin n)) (labelsAt n) (M.iid n) K hm 0]
    exact sample_mono _ _ _ _ _ (M.gap_nonneg t k)
  have hle (k) := mul_le_mul_of_nonneg_left (M.gap_bound sm hu hm k K) (h k)
  have hsum := weighted_majorant t b c (cavityError t b (Fintype.card L) m n)
  have he := Summable.of_nonneg_of_le hp hle hsum.summable
  exact ⟨he,(he.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

theorem cavityError_small (t b : ℝ) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, cavityError t b q m n ≤ ε := by
  have hm := (step_zero (q:ℝ)).sqrt
  have hn := (tendsto_natCast_atTop_atTop.const_div_atTop (2*t^2*b^2+t*b+1)).add
    (step_zero (2*t*b))
  simp only [sqrt_zero,zero_add,rootStep] at hm hn
  filter_upwards [hm.eventually_lt_const (half_pos hε)] with m h₁
  filter_upwards [hn.eventually_lt_const (half_pos hε)] with n h₂
  exact (add_le_add h₂.le h₁.le).trans_eq (add_halves _)

end SBM
end Visibility

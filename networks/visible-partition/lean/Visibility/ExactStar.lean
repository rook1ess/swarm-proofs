module
public import Visibility.CountStars

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Function Astra.Binary
namespace Star
variable {n : ℕ}

def bits (n : ℕ) : Finset (Fin n) ≃ Obs (Fin n) where
  toFun s i := decide (i ∈ s)
  invFun g := Finset.univ.filter fun i => g i = true
  left_inv s := by ext; simp
  right_inv g := by funext i; simp

theorem trial_bits (h : Fin n → ℝ) (u : ℝ) (hv : Valid h u) (s : Finset (Fin n)) :
    (trial h u).weight (bits n s) =
      u^s.card * (∏ i ∈ s, h i) * ∏ i, if i ∈ s then 1 else 1-u*h i := by
  have he : u^s.card * (∏ i ∈ s, h i) = ∏ i ∈ s, u * h i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [he,← Fintype.prod_ite_mem,← Finset.prod_mul_distrib]
  change (∏ i, (coin (u*h i)).weight (bits n s i)) = _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [coin,clip_eq (hv i).1.le (hv i).2.le, bits,hi]

end Star

namespace SBM
open Visibility.Star
variable {L : Type*} [Fintype L] {n : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def fan (t : ℝ) (a : L) (x : Labels n L) :=
  trial (fun i => M.kernel a (x i)) (t/n)

omit [NeZero n] in
theorem fan_valid (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (a : L) (x : Labels n L) : Valid (fun i => M.kernel a (x i)) (t/n) :=
  fun i => ⟨mul_pos sm.pos (M.positive _ _), (sm.bound (hu _ _)).trans_lt (by norm_num)⟩

/-- The expected value of any statistic of the Bernoulli star, including
the prior weight of the new label, is an exact sum over ordered lists. -/
theorem exact_star (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (a : L) (x : Labels n L) (f : Obs (Fin n) → ℝ) :
    HasSum (fun k => pois t k * (positions n k).expect
      (fun z => M.listWeight t a x z * f (bits n (occupied z))))
      (M.prior.weight a * (M.fan t a x).expect f) := by
  classical
  let h := fun i => M.kernel a (x i)
  let c := fun (s : Finset (Fin n)) =>
    M.prior.weight a * (exp t * ∏ i, if i ∈ s then 1 else 1-t/n*h i) *
    (∏ i ∈ s, h i) * f (bits n s)
  have he (k) (z : Fin k → Fin n) : M.listWeight t a x z * f (bits n (occupied z)) =
      if Injective z then c (occupied z) else 0 := by
    by_cases hi : Injective z
    · simp only [listWeight,hi,↓reduceIte,c,vacuum,occupied,Finset.prod_image hi.injOn,h]
      rfl
    · simp [listWeight,hi]
  have hsum := count_all t _ c he
  suffices ∑ s, exp (-t)*(t/n)^s.card*c s = M.prior.weight a * (M.fan t a x).expect f by
    rwa [← this]
  rw [expect,Finset.mul_sum]
  apply Fintype.sum_equiv (bits n)
  intro s
  rw [fan,trial_bits h _ (M.fan_valid sm hu a x),exp_neg]
  unfold c
  field_simp

end SBM
end Visibility

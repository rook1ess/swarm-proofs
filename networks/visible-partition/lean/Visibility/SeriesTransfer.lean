module
public import Visibility.RootOscillation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Real Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n m : ℕ} [NeZero n] (M : SBM L) {t b c ε C : ℝ}

theorem majorant_sum (t b c ε : ℝ) :
    HasSum (fun k => pois t k * c^k * (exp t * b^k * ε)) (exp (t*c*b)*ε) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (t*c*b)).mul_right ε
  rw [← Real.exp_eq_exp_ℝ] at hs
  convert hs using 1
  funext k
  simp only [pois,mul_pow,exp_neg]
  field_simp

theorem series_transfer (sm : Small (t/n) b) (hu : ∀ a d, M.kernel a d ≤ b)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hm : 0 < m) (K : Labels n L → FiniteLaw Y)
    {F : ℕ → Eval (Labels n L)} {G : Eval (Labels n L)}
    (hs : ∀ Q, HasSum (fun k => pois t k * F k Q) (G Q))
    (he : ∀ k Q, |F k Q| ≤ c^k * (C * M.gapTotal t k Q + exp t * b^k * ε)) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (fun Q => |G Q|) ≤
      C * (exp (t*c*4*b) * cavityError t b (Fintype.card L) m n) + exp (t*c*b)*ε := by
  let p := uniform (Fin n)
  let V := labelsAt (L := L) n
  let D := fun k (Q : FiniteLaw (Labels n L)) => pois t k * c^k * (C * M.gapTotal t k Q + exp t * b^k * ε)
  have ht : 0 < t := by
    simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  have hd (k Q) : |pois t k * F k Q| ≤ D k Q := by
    rw [abs_mul,abs_of_nonneg (pois_nonneg ht.le _)]
    exact (mul_le_mul_of_nonneg_left (he k Q) (pois_nonneg ht.le _)).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨h₁,h₂⟩ := M.weighted_gap sm hu hc hm K
  have hl := (h₁.hasSum.mul_left C).add (majorant_sum t b c ε)
  have heq (k) : sample p V (M.iid n) K m (D k) =
      C * (pois t k * c^k * sample p V (M.iid n) K m (M.gapTotal t k)) +
        pois t k * c^k * (exp t * b^k * ε) := by
    unfold D
    rw [Pin.sample_mul,Pin.sample_add,Pin.sample_mul,Pin.sample_const _ _ _ _ hm]
    ring
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h₂ hC)
    (le_refl (exp (t*c*b)*ε)))
  apply sample_majorant p V (M.iid n) K hm hs hd
  simp_rw [heq]
  exact hl

end SBM
end Visibility

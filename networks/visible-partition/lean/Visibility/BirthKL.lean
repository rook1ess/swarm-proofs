module
public import Visibility.ReferenceStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Real Astra.Binary GraphKL
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n k m : ℕ} [NeZero n] (M : SBM L) {t b d c : ℝ}

def birthKL (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  KL (M.birth t Q) (reference (Fin n) (t/n))

def entropyTerm (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => M.logTerm t Q z - Λ (M.mass t (kids Q z))

theorem entropy_series (ht : 0 ≤ t) (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    HasSum (fun k => pois t k * M.entropyTerm t k Q) (M.birthKL t Q - M.psi t (emp Q)) := by
  have h := ((M.exact_birth sm hu Q fun y => M.birthLog t Q y - 1).add
    (pois_total t)).sub (M.site_sum ht (emp Q))
  rw [expect_sub,expect_const,sub_add_cancel] at h
  change HasSum _ ((M.birth t Q).expect (M.birthLog t Q) - M.psi t (emp Q))
  convert h using 1
  funext k
  rw [entropyTerm,expect_sub,site,draw_sites Q k (M.lambda_mass_cont t)]
  unfold logTerm
  simp only [expect_add,expect_const,mul_sub,mul_add,mul_one]

theorem entropy_estimate (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hc : b ≤ c) (hdc : d⁻¹ ≤ c) (h₂ : 2 ≤ c) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    |M.entropyTerm t k Q| ≤
      c^k * (2 * exp (t*b) * M.gapTotal t k Q + exp t * b^k * ((2*t^2+t)/n)) := by
  have hb := sm.hpos
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hk : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (@Nat.lt_two_pow_self k).le
  have hk' := hk.trans (pow_le_pow_left₀ (by norm_num) h₂ k)
  have hone := one_le_pow₀ (show 1 ≤ c by linarith) (n := k)
  have he : (2*t^2+k*t)/n ≤ c^k * ((2*t^2+t)/n) := by
    rw [← mul_div_assoc,mul_add]
    apply div_le_div_of_nonneg_right _ hn.le
    exact add_le_add (le_mul_of_one_le_left (by positivity) hone)
      (mul_le_mul_of_nonneg_right hk' ht.le)
  apply (abs_expect_sum (positions n k) _).trans
  rw [← joint_mean,← expect_mul_left,← (positions n k).expect_const (exp t*b^k*((2*t^2+t)/n)),
    ← expect_add,← expect_mul_left]
  apply expect_mono
  intro z
  apply (abs_sub_le _ (Λ (M.listMass t Q z)) _).trans
  apply (add_le_add ((M.logTerm_estimate hn sm (fun a i => (hw a i).2) Q z).trans
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (M.entropy_compare ht hd sm hw hc hdc Q z)).trans_eq
  ring

theorem birth_entropy (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hdc : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
      (fun Q => |M.birthKL t Q - M.psi t (emp Q)|) ≤
      2*exp (t*b) * (exp (t*c*4*b)*cavityError t b (Fintype.card L) m n) +
        exp (t*c*b)*((2*t^2+t)/n) :=
  M.series_transfer sm (fun a i => (hw a i).2) (by linarith : 0 ≤ c)
    (by positivity : 0 ≤ 2*exp (t*b)) hm K (F := M.entropyTerm t)
    (G := fun Q => M.birthKL t Q - M.psi t (emp Q))
    (M.entropy_series ht.le sm (fun a i => (hw a i).2))
    (M.entropy_estimate ht hd sm hw hc hdc h₂)

end SBM
end Visibility

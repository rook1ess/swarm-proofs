module

public import Astra.TensorTest

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
variable {L : Type} [Fintype L] [Nonempty L] {D E : Evaluator L}
  {A B r t : ℝ} {w : L → Msg L → ℝ}
  (hw : ∀ a, SampleTest 1 (w a))

omit [Nonempty L] in
include hw in
theorem tensor_inner_cont (he : Limited E) (k : ℕ) :
    Continuous (fun u => E (fun v => tensor w u v^k)) := by
  obtain ⟨M,hM⟩ := he.2
  obtain ⟨g,hg,hh⟩ := tensor_factor hw he.1 (hM.raw le_rfl) k (.zero 1 (by norm_num))
  simp only [one_mul] at hh
  simp_rw [hh]
  exact continuous_const.mul hg.cont

include hw in
theorem tensor_series (hd : Limited D) (he : Limited E) (ht : |t| < 1) :
    HasSum (fun k : ℕ => logCoef k*t^(k+2)*
      D (fun u => E (fun v => tensor w u v^(k+2))))
      (D (fun u => E (fun v => Λ (1-t*tensor w u v)))) := by
  obtain ⟨M,hM⟩ := he.2
  have hm := (hM.raw (le_refl 1)).nonneg
  let F (k : ℕ) (u : Msg L) := logCoef k*t^(k+2)*E (fun v => tensor w u v^(k+2))
  have hv : Summable (fun k : ℕ => |t|^(k+2)*M) := by
    simp only [pow_add]
    exact ((hasSum_geometric_of_lt_one (abs_nonneg t) ht).summable.mul_right _).mul_right _
  have hb k u : |F k u| ≤ |t|^(k+2)*M := by
    have hh := (tensor_one hw u).moment (k+2)
    unfold F
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (logCoef_range _).1]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (logCoef_range _).2)
      (hM _ hh.cont hh.bound) (abs_nonneg _) (by positivity)
  have hs (u : Msg L) : HasSum (fun k => F k u) (E (fun v => Λ (1-t*tensor w u v))) :=
    he.log_series (tensor_one hw u).cont (tensor_one hw u).bound ht
  have hh := hd.series (F := F) hv (fun k => continuous_const.mul (tensor_inner_cont hw he (k+2))) hb hs
  have hF k : D (F k) = logCoef k*t^(k+2)*
      D (fun u => E (fun v => tensor w u v^(k+2))) := hd.1.scale (tensor_inner_cont hw he _) _
  simpa only [hF] using! hh

include hw in
theorem tensor_log_bound (hd : Limited D) (he : Limited E) (ht : |t| < 1)
    (ha : SampleBound D A r) (hb : SampleBound E B r) (hr : 0 ≤ r) (hs : |t| *r^2 < 1) :
    |D (fun u => E (fun v => Λ (1-t*tensor w u v)))| ≤ (1-|t| *r^2)⁻¹*(A*B) := by
  let s := |t| *r^2
  have hp : 0 ≤ s := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hz := mul_nonneg ha.nonneg hb.nonneg
  have hG := (hasSum_geometric_of_lt_one hp hs).mul_right (A*B)
  have hL := tensor_series hw hd he ht
  have hh (k : ℕ) :
      |logCoef k*t^(k+2)*D (fun u => E (fun v => tensor w u v^(k+2)))| ≤ s^k*(A*B) := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (logCoef_range k).1]
    apply (mul_le_mul (mul_le_of_le_one_left (by positivity) (logCoef_range k).2)
      (tensor_bound hw hd.1 he.1 ha hb hr _) (abs_nonneg _) (by positivity)).trans
    rw [mul_left_comm,← mul_pow,mul_comm (A*B)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hs.le (by omega)) hz
  exact abs_le.mpr ⟨hasSum_le (fun n => (abs_le.mp (hh n)).1) hG.neg hL,
    hasSum_le (fun n => (abs_le.mp (hh n)).2) hL hG⟩

end Astra

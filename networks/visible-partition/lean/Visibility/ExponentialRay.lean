module
public import Visibility.AnalyticTail

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (D : C(X,ℝ) →L[ℝ] ℝ) {F G : ℝ → C(X,ℝ)}

variable (g : I → ℝ) (B : I → C(X,ℝ)) (hb : ∀ i v, 0 < B i v)


def ray (g : I → ℝ) (B : I → C(X,ℝ)) (s : ℝ) : C(X,ℝ) :=
  ∑ i, exp (s*g i) • B i

omit [CompactSpace X] in
theorem ray_eval (s : ℝ) (v : X) :
    ray g B s v = ∑ i, exp (s*g i)*B i v := by
  simp only [ray,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

include hb in
omit [CompactSpace X] in
theorem ray_positive [Nonempty I] (s : ℝ) (v : X) : 0 < ray g B s v := by
  rw [ray_eval]
  exact Finset.sum_pos (fun i _ => mul_pos (exp_pos _) (hb i v)) Finset.univ_nonempty

theorem ray_analytic (s : ℝ) : AnalyticAt ℝ (ray g B) s := by
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((analyticAt_id.mul (analyticAt_const (v := g i))).rexp).smul analyticAt_const

omit [CompactSpace X] in
theorem ray_derivative (s : ℝ) (v : X) :
    HasDerivAt (fun t => ray g B t v) (ray g (fun i => g i • B i) s v) s := by
  simp only [ray_eval,ContinuousMap.smul_apply,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have he := (((hasDerivAt_id' s).mul_const (g i)).exp).mul_const (B i v)
  simpa only [one_mul,mul_assoc] using he

variable [Nonempty I]
def logRay (s : ℝ) := logValue (ray g B s) (ray_positive g B hb s)

theorem ray_unique {u : ℝ} (hz : ∀ t, u ≤ t → D (logRay g B hb t) = 0) :
    ∀ s, D (logRay g B hb s) = 0 :=
  logarithm_unique D (ray_positive g B hb) (ray_analytic g B) (ray_analytic g _)
    (ray_derivative g B) hz

omit [CompactSpace X] in
theorem ray_translation (a s : ℝ) :
    logRay g B hb s =
      (s*a) • (1 : C(X,ℝ)) + logRay (fun i => g i-a) B hb s := by
  have he : ray g B s = exp (s*a) • ray (fun i => g i-a) B s := by
    unfold ray
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,← exp_add,show s*a+s*(g i-a) = s*g i by ring]
  ext v
  simp only [logRay,logValue,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  rw [he,ContinuousMap.smul_apply,smul_eq_mul,log_mul (exp_pos _).ne'
    (ray_positive _ _ hb _ _).ne',log_exp]

end MonoRay
end Visibility

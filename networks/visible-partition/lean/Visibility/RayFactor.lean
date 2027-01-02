module
public import Visibility.RayTail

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

variable (hi : ∃ i, g i = 0) (hg : ∀ i, g i ≤ 0)


include hb hi

omit [CompactSpace X] in
theorem split_entry (n : ℕ) (s : ℝ) (v : X) (i : I) :
    exp ((n+s)*g i)*B i v =
      (if g i = 0 then B i v else 0) +
        leading g B v*(tail g B n v i * exp (g i)^s) := by
  have hp := leading_pos g B hb hi v
  by_cases h : g i = 0
  · simp [tail,part,h]
  simp only [tail,part,ite_eq_right h,ContinuousMap.mul_apply,inverse_value _ (leading_pos g B hb hi),
    zero_add,Real.rpow_def_of_pos (exp_pos _),log_exp,add_mul,exp_add,exp_nat_mul]
  rw [mul_comm (g i) s]
  field_simp

omit [CompactSpace X] in
theorem ray_factor (n : ℕ) (s : ℝ) (v : X) :
    ray g B (n+s) v =
      leading g B v*(1+profile (tail g B n v) (fun i => exp (g i)) s) := by
  rw [ray_eval]
  simp_rw [fun i => split_entry g B hb hi n s v i]
  rw [Finset.sum_add_distrib,← leading_eval,← Finset.mul_sum,mul_add,mul_one]
  rfl

variable [Nonempty I]
omit [CompactSpace X] in
theorem log_factor (n : ℕ) (s : ℝ) (v : X) :
    logRay g B hb (n+s) v =
      logValue (leading g B) (leading_pos g B hb hi) v +
      log (1+profile (tail g B n v) (fun i => exp (g i)) s) := by
  have hp : 0 ≤ profile (tail g B n v) (fun i => exp (g i)) s :=
    Finset.sum_nonneg fun i _ => mul_nonneg (tail_nonneg g B hb hi n v i)
      (Real.rpow_nonneg (exp_pos _).le _)
  change log (ray g B (n+s) v) = log (leading g B v)+_
  rw [ray_factor g B hb hi,log_mul (leading_pos g B hb hi v).ne'
    (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hp))]

include hg in
theorem normalized_zero (hn : ∀ n : ℕ, D (logRay g B hb n) = 0) :
    ∀ t : ℝ, D (logRay g B hb t) = 0 := by
  obtain ⟨n,hN⟩ := tail_small g B hg
  have he (k : ℕ) : D (logRay g B hb (n+(k:ℝ))) = 0 := by
    rw [← Nat.cast_add];exact hn _
  have hx (i : I) : exp (g i) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (hg i)⟩
  apply ray_unique D g B hb (u := n)
  intro t ht
  have hh := log_interpolation D (F := fun s => logRay g B hb (n+s))
    (tail_nonneg g B hb hi n) hx hN (fun z _ => log_factor g B hb hi n z) he (sub_nonneg.mpr ht)
  rwa [add_sub_cancel] at hh

end MonoRay
end Visibility

module
public import Visibility.OrderedQuadratic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Astra.Binary


theorem constant_form (c : ℝ) : Form (fun _ : Msg L => c) :=
  ⟨fun _ => c,fun u => (linear_const c u).symm⟩

theorem output_form (y : Y) : Form (W.weight y) :=
  ⟨fun i => (W.kernel i).weight y,fun _ => rfl⟩

def outputSquare (y : Y) :=
  quadratic (output_form W y) (constant_form 1) (fun _ => zero_lt_one)

def outputEntropy (y : Y) :=
  entropyPerspective (output_form W y) (constant_form (W.base.weight y))
    (W.weight_pos y) (fun _ => W.full y)

theorem cost_outputs : costTest W = ∑ y, outputEntropy W y := by
  ext u
  rw [ContinuousMap.sum_apply]
  have he := W.cost_join u zero_lt_one
  simp only [one_mul,Astra.Λ_one,zero_add] at he
  exact he.symm

theorem output_square_sum (y : Y) :
    outputSquare W y = ∑ x : Fin 2 → L, (∏ i, (W.kernel (x i)).weight y) • monomial x := by
  ext u
  simp only [outputSquare,quadratic,ContinuousMap.coe_mk,div_one,Side.weight,linearTest,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,monomial,
    ContinuousMap.prod_apply,position]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin 2 => fun a => (W.kernel a).weight y * u.val a),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

include hb hr in
theorem output_square_bound (y : Y) (D : Dual L) :
    |D (outputSquare W y)| ≤ radius D hd b r/d*r^2 := by
  rw [output_square_sum,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (monomial_sum D hd hb.le hr.le 2)
  apply Finset.sum_le_sum
  intro x _
  have he : 0 ≤ ∏ i, (W.kernel (x i)).weight y :=
    Finset.prod_nonneg (fun _ _ => nonneg _ _)
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg he]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => nonneg _ _) (fun i _ => Pin.weight_le _ _)

variable [Nonempty L]

theorem output_comparison (y : Y) {D : Dual L} (hp : Positive D) :
    |D (outputEntropy W y)| ≤ (floorWeight W y)⁻¹*D (outputSquare W y) := by
  have he := entropy_perspective_expansion (output_form W y) (constant_form (W.base.weight y))
    (W.weight_pos y) (fun _ => W.full y)
  have hn := he.support (fun z u => sub_nonneg.mpr
    (kl_support (W.weight_pos y u) (W.full y) (div_pos (W.weight_pos y z) (W.full y))))
  rw [outputEntropy,outputSquare,abs_of_nonneg (hp _ hn),← smul_eq_mul,← map_smul]
  apply he.compare ((square_expansion _ _ _).scale (floorWeight W y)⁻¹) hp
  intro z u
  apply (excess_upper (W.weight_pos y u) (W.full y) (div_pos (W.weight_pos y z) (W.full y))).trans
  simp only [squareRem,div_one,mul_one,div_mul_cancel₀ _ (W.full y).ne',← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (floor_positive W y) (weight_min W y z)

end Ordered
end Visibility

module

public import Astra.Insertion
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type*} [Fintype L]

def linearTest (c : L → ℝ) (u : Msg L) := ∑ a, c a * u.val a

theorem linear_cont (c : L → ℝ) : Continuous (linearTest c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (coord_cont a)

theorem linear_const (x : ℝ) (u : Msg L) : linearTest (fun _ => x) u = x := by
  rw [linearTest, ← Finset.mul_sum, u.property.2, mul_one]

theorem linear_combo (c : L → ℝ) (x y : ℝ) (u : Msg L) :
    linearTest (fun a => x * c a + y) u = x * linearTest c u + y := by
  simp only [linearTest, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    u.property.2, mul_one]

/-- A continuous convex test with a supporting affine function at each point.
    An affine function on the simplex is represented by its vertex values. -/
def Supported (f : Msg L → ℝ) : Prop :=
  Continuous f ∧ ∀ u, ∃ c : L → ℝ, linearTest c u = f u ∧ ∀ v, linearTest c v ≤ f v

def Refines (μ ν : Law L) : Prop :=
  ∀ f : Msg L → ℝ, Supported f → (∫ u, f u ∂μ.toMeasure) ≤ ∫ u, f u ∂ν.toMeasure

theorem Refines.refl (μ : Law L) : Refines μ μ := fun _ _ => le_rfl

theorem Refines.trans {μ ν ξ : Law L} (h : Refines μ ν) (g : Refines ν ξ) : Refines μ ξ :=
  fun f hf => (h f hf).trans (g f hf)

def expTest (c : L → ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => Real.exp (linearTest c u), (linear_cont c).rexp⟩

theorem support_exp (c : L → ℝ) : Supported (expTest c) := by
  refine ⟨(expTest c).continuous,fun u => ?_⟩
  let z := linearTest c u
  refine ⟨fun a => Real.exp z * c a + (Real.exp z - Real.exp z * z),?_,?_⟩
  · rw [linear_combo]
    change Real.exp z * z + (Real.exp z - Real.exp z * z) = Real.exp z
    ring
  · intro v
    rw [linear_combo]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (linearTest c v-z))
      (Real.exp_pos z).le
    rw [← Real.exp_add, add_sub_cancel] at hh
    change _ ≤ Real.exp (linearTest c v)
    linarith

def expSpan (L : Type*) [Fintype L] := Submodule.span ℝ (Set.range (expTest (L := L)))

theorem exp_mem (c : L → ℝ) : expTest c ∈ expSpan L := Submodule.subset_span ⟨c,rfl⟩

theorem exp_one : (1 : C(Msg L,ℝ)) ∈ expSpan L := by
  have he : (1 : C(Msg L,ℝ)) = expTest (fun _ => 0) := by
    ext u
    simp [expTest,linear_const]
  rw [he]
  exact exp_mem _

theorem exp_mul {f g : C(Msg L,ℝ)} (hf : f ∈ expSpan L) (hg : g ∈ expSpan L) :
    f*g ∈ expSpan L := by
  unfold expSpan at hf hg
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ expSpan L)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    have he : expTest a * expTest b = expTest (fun i => a i+b i) := by
      ext u
      simp [expTest,linearTest,add_mul,Finset.sum_add_distrib, Real.exp_add]
    rw [he]
    exact exp_mem _
  · intro y _
    rw [zero_mul]; exact (expSpan L).zero_mem
  · intro x _
    rw [mul_zero]; exact (expSpan L).zero_mem
  · intro x y z _ _ _ h k
    rw [add_mul]; exact (expSpan L).add_mem h k
  · intro x y z _ _ _ h k
    rw [mul_add]; exact (expSpan L).add_mem h k
  · intro r x y _ _ h
    rw [smul_mul_assoc]; exact (expSpan L).smul_mem r h
  · intro r x y _ _ h
    rw [mul_smul_comm]; exact (expSpan L).smul_mem r h

def expAlg (L : Type*) [Fintype L] : Subalgebra ℝ C(Msg L,ℝ) where
  carrier := expSpan L
  mul_mem' := exp_mul
  one_mem' := exp_one
  zero_mem' := (expSpan L).zero_mem
  add_mem' := (expSpan L).add_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (expSpan L).smul_mem r exp_one

theorem exp_separates : (expAlg L).SeparatesPoints := by
  classical
  intro x y h
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun he => h (Subtype.ext he))
  let c := fun b : L => if a=b then (1:ℝ) else 0
  have he : expTest c x ≠ expTest c y := by
    simpa [expTest,linearTest,c,ite_mul] using ha
  exact ⟨expTest c,⟨expTest c,exp_mem c,rfl⟩,he⟩

theorem exp_integral_ext {μ ν : Law L}
    (he : ∀ c, ∫ u, expTest c u ∂μ.toMeasure = ∫ u, expTest c u ∂ν.toMeasure)
    (f : C(Msg L,ℝ)) (hf : f ∈ expSpan L) :
    ∫ u, f u ∂μ.toMeasure = ∫ u, f u ∂ν.toMeasure := by
  unfold expSpan at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c,rfl⟩ := h
    exact he c
  | zero => simp
  | add f g _ _ a b =>
    simp only [ContinuousMap.add_apply, integral_add (compact_int f.continuous)
      (compact_int g.continuous),a,b]
  | smul c f _ a =>
    simp only [ContinuousMap.smul_apply, integral_smul,a]

theorem integral_lipschitz (μ : Law L) (f g : C(Msg L,ℝ)) :
    |(∫ u, f u ∂μ.toMeasure)-(∫ u, g u ∂μ.toMeasure)| ≤ ‖f-g‖ := by
  rw [← integral_sub (compact_int f.continuous) (compact_int g.continuous),← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := fun u => f u - g u)
      (Filter.Eventually.of_forall fun u => (f-g).norm_coe_le_norm u)

theorem Refines.antisymm {μ ν : Law L} (h : Refines μ ν) (k : Refines ν μ) : μ = ν := by
  have he (c : L → ℝ) : ∫ u, expTest c u ∂μ.toMeasure = ∫ u, expTest c u ∂ν.toMeasure :=
    le_antisymm (h _ (support_exp c)) (k _ (support_exp c))
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g := f.toContinuousMap
  change (∫ u, g u ∂μ.toMeasure) = (∫ u, g u ∂ν.toMeasure)
  by_contra hn
  let ε := |(∫ u, g u ∂μ.toMeasure) - (∫ u, g u ∂ν.toMeasure)|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a,ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (expAlg L) exp_separates g _ (show 0 < ε/3 by positivity)
  have heq := exp_integral_ext he a.val a.property
  have h1 := (integral_lipschitz μ a.val g).trans ha.le
  have h2 := (integral_lipschitz ν a.val g).trans ha.le
  rw [abs_le] at h1 h2
  have h3 : ε ≤ ε/3 + ε/3 := by
    conv_lhs => unfold ε
    rw [abs_le]
    constructor <;> linarith
  linarith

end Astra

module
public import Visibility.WindowControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {I : Type*} [TopologicalSpace I] [CompactSpace I] (T : I × I → ℝ)


omit [CompactSpace I] in
theorem block (hc : Continuous T) (i : I) (hi : 0 < T (i,i)) :
    ∃ U : Set I, ∃ c : ℝ, IsOpen U ∧ i ∈ U ∧ 0 < c ∧
      ∀ j ∈ U, ∀ k ∈ U, 1 ≤ c*T (j,k) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hi
  have hm : {p | a < T p} ∈ 𝓝 (i,i) := (isOpen_lt continuous_const hc).mem_nhds ha'
  obtain ⟨u,hu,v,hv,he⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨U,hU,hop,hi'⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  refine ⟨U,a⁻¹,hop,hi',inv_pos.mpr ha,fun j hj k hk => ?_⟩
  have hh : a < T (j,k) := he ⟨(hU hj).1,(hU hk).2⟩
  rw [le_inv_mul_iff₀ ha,mul_one]
  exact hh.le

theorem block_cover (hc : Continuous T) (hi : ∀ i, 0 < T (i,i)) :
    ∃ (J : Finset I) (U : I → Set I) (c : I → ℝ),
      (∀ i, 0 < c i) ∧ (∀ i, ∃ j ∈ J, i ∈ U j) ∧
      ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, 1 ≤ c j*T (x,y) := by
  choose U c ho hm hp he using fun i => block T hc i (hi i)
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun i _ => Set.mem_iUnion.mpr ⟨i,hm i⟩)
  refine ⟨J,U,c,hp,?_,he⟩
  intro i
  obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ i))
  exact ⟨j,hj,h⟩

theorem threshold_cover (hc : Continuous T) (hi : ∀ i, 0 < T (i,i))
    (hn : ∀ p, 0 ≤ T p) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : Set I) (F : I → ℝ), (∀ i ∈ A, 0 ≤ F i) → ∀ δ : ℝ, 0 < δ →
      ∃ (J : Finset I) (f : I → I) (c : I → ℝ),
        (∀ j, 0 < c j) ∧ (∀ j ∈ J, f j ∈ A) ∧
        (∑ j ∈ J, c j*F (f j)) ≤ K*δ ∧
        ∀ i ∈ A, 1 ≤ δ⁻¹*F i + ∑ j ∈ J, c j*T (f j,i) := by
  classical
  obtain ⟨J,U,c,hc',hu,he⟩ := block_cover T hc hi
  have hsum : 0 ≤ ∑ j ∈ J, c j := Finset.sum_nonneg fun _ _ => (hc' _).le
  refine ⟨1+∑ j ∈ J, c j,by positivity,?_⟩
  intro A F hF δ hδ
  let ok := fun j => ∃ i ∈ A, i ∈ U j ∧ F i < δ
  let B := J.filter ok
  let f := fun j => if h : ok j then Classical.choose h else j
  have hf (j) (hj : j ∈ B) : f j ∈ A ∧ f j ∈ U j ∧ F (f j) < δ := by
    have h := (Finset.mem_filter.mp hj).2
    rw [show f j = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨B,f,c,hc',fun j hj => (hf j hj).1,?_,?_⟩
  · apply (Finset.sum_le_sum (s := B) fun j hj =>
      mul_le_mul_of_nonneg_left (hf j hj).2.2.le (hc' j).le).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ok J) (fun _ _ _ => (hc' _).le)).trans
        (le_add_of_nonneg_left zero_le_one)) hδ.le
  · intro i hi'
    have hh (j) (_ : j ∈ B) := mul_nonneg (hc' j).le (hn (f j,i))
    by_cases h : F i < δ
    · obtain ⟨j,hj,hi⟩ := hu i
      have hB : j ∈ B := Finset.mem_filter.mpr ⟨hj,i,hi',hi,h⟩
      exact ((he j _ (hf j hB).2.1 _ hi).trans (Finset.single_le_sum hh hB)).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hδ).le (hF i hi')))
    · apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg hh)
      rw [le_inv_mul_iff₀ hδ,mul_one]
      exact le_of_not_gt h

end Ordered
end Visibility

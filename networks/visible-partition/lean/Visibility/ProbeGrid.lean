module
public import Visibility.ProbeBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open MeasureTheory
variable {L I : Type*} [Fintype L] [Fintype I] (M : SBM L) {μ ν : Law L}
    {δ B : ℝ}

theorem probe_mono (h : Astra.Refines μ ν) (v : Msg L) : M.probe μ v ≤ M.probe ν v := by
  let τ : Law L := ⟨Measure.dirac v,inferInstance⟩
  have he := M.coupling_mono h τ
  rw [M.coupling_comm μ,M.coupling_comm ν] at he
  change (∫ u, M.probe μ u ∂Measure.dirac v) ≤ ∫ u, M.probe ν u ∂Measure.dirac v at he
  simpa only [integral_dirac] using he

theorem H_probe (h : ∀ v, M.probe μ v ≤ M.probe ν v + B) :
    M.H μ ≤ M.H ν + B := by
  have hh (ξ : Law L) : M.coupling ξ μ ≤ M.coupling ξ ν + B := by
    apply (integral_mono (compact_int (M.probe_cont μ))
      ((compact_int (M.probe_cont ν)).add (integrable_const _)) h).trans_eq
    simp only [Pi.add_apply]
    rw [integral_add (compact_int (M.probe_cont ν)) (integrable_const _)]
    simp [coupling]
  have h₁ := hh μ
  have h₂ := hh ν
  rw [M.coupling_comm ν μ] at h₂
  rw [H_coupling,H_coupling]
  linarith

def Grid (S : Finset (Msg L)) (δ : ℝ) :=
  ∀ v, ∃ u ∈ S, ∀ μ, |M.probe μ v - M.probe μ u| ≤ δ

theorem grid_exists (hδ : 0 < δ) : ∃ S, M.Grid S δ := by
  let F := (⟨_,M.lambda_link_cont⟩ : C(Msg L × Msg L,ℝ)).curry
  let U := fun u => {v | ‖F v - F u‖ < δ}
  have ho (u) : IsOpen (U u) := isOpen_lt ((F.continuous.sub continuous_const).norm) continuous_const
  have hc : Set.univ ⊆ ⋃ u, U u := fun v _ => Set.mem_iUnion.mpr ⟨v,by simp [U,hδ]⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨S,fun v => ?_⟩
  obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ v))
  refine ⟨u,hu,fun μ => ?_⟩
  rw [probe,probe,← integral_sub (compact_int (M.log_link_cont v)) (compact_int (M.log_link_cont u))]
  have he : ‖∫ z, (F v - F u) z ∂μ.toMeasure‖ ≤ ‖F v-F u‖ := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := μ.toMeasure) (f := fun z => (F v - F u) z)
      (Eventually.of_forall (F v-F u).norm_coe_le_norm)
  exact he.trans (le_of_lt h)

theorem grid_H {S : Finset (Msg L)} (hS : M.Grid S δ)
    (h : ∀ v ∈ S, M.probe μ v ≤ M.probe ν v + B) :
    M.H μ ≤ M.H ν + (B+2*δ) := by
  apply M.H_probe
  intro v
  obtain ⟨u,hu,h'⟩ := hS v
  linarith [(abs_le.mp (h' μ)).2,(abs_le.mp (h' ν)).1,h u hu]

theorem grid_variation {S : Finset (Msg L)} (hS : M.Grid S δ) (μ ν : Law L) :
    M.H μ ≤ M.H ν + ((∑ v ∈ S, |M.probe μ v-M.probe ν v|) + 2*δ) := by
  apply M.grid_H hS
  intro v hv
  have h := Finset.single_le_sum (f := fun v => |M.probe μ v-M.probe ν v|)
    (fun _ _ => abs_nonneg _) hv
  linarith [le_abs_self (M.probe μ v-M.probe ν v)]

theorem pooled_H (p : FiniteLaw I) (x : I → Law L)
    (h : ∀ i j, Astra.Refines (x i) (x j) ∨ Astra.Refines (x j) (x i)) :
    M.H (pooled p x) ≤ p.expect (fun i => M.H (x i)) := by
  have he (ν : Law L) : M.coupling (pooled p x) ν =
      p.expect (fun i => M.coupling (x i) ν) := pooled_eval p x (M.probe_cont ν)
  have hc (i) : M.coupling (x i) (pooled p x) =
      p.expect (fun j => M.coupling (x j) (x i)) := by rw [M.coupling_comm,he]
  have hl := p.expect_mono fun i => p.expect_mono fun j => M.ordered_square (h j i)
  simp only [expect_mul_left,expect_add,expect_const] at hl
  simp only [H_coupling,he,hc,expect_div]
  linarith

end SBM
end Visibility

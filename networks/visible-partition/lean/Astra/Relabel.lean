module

public import Astra.Consequences

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Equiv Filter Topology

variable {L : Type*} [Fintype L]

def relabel (σ : Perm L) (u : Msg L) : Msg L :=
  ⟨fun a => u.val (σ a),fun _ => u.property.1 _,
    (Equiv.sum_comp σ u.val).trans u.property.2⟩

theorem relabel_cont (σ : Perm L) : Continuous (relabel σ) :=
  Continuous.subtype_mk (continuous_pi fun a => coord_cont (σ a)) _

def Invariant (μ : Law L) : Prop :=
  ∀ σ : Perm L, ∀ f : Msg L → ℝ, Continuous f →
    (∫ u, f (relabel σ u) ∂μ.toMeasure) = ∫ u, f u ∂μ.toMeasure

theorem invariant_limit {I : Type*} {l : Filter I} [l.NeBot] {m : I → Law L} {μ : Law L}
    (hm : Tendsto m l (𝓝 μ)) (h : ∀ i, Invariant (m i)) : Invariant μ := by
  intro σ f hf
  have h₁ := (law_cont (hf.comp (relabel_cont σ))).continuousAt.tendsto.comp hm
  have h₂ := (law_cont hf).continuousAt.tendsto.comp hm
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun i => h i σ f hf)) h₂

theorem invariant_map {μ : Law L} (h : Invariant μ) (σ : Perm L) :
    μ.toMeasure.map (relabel σ) = μ.toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (relabel_cont σ).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h _ _ f.continuous

def relabelAll {k : ℕ} (σ : Perm L) (v : Children L k) : Children L k :=
  fun i => relabel σ (v i)

theorem invariant_all {μ : Law L} (h : Invariant μ) (σ : Perm L) (k : ℕ)
    {f : Children L k → ℝ} (hf : Continuous f) :
    (∫ v, f (relabelAll σ v) ∂draws μ k) = ∫ v, f v ∂draws μ k := by
  have h₁ : Continuous (relabelAll (k := k) σ) :=
    continuous_pi fun i => (relabel_cont σ).comp (continuous_apply i)
  rw [← integral_map h₁.measurable.aemeasurable hf.aestronglyMeasurable]
  have h₂ : Measure.map (relabelAll σ) (draws μ k) = draws μ k := by
    unfold draws relabelAll
    rw [Measure.pi_map_pi (f := fun _ => relabel σ)
      (fun _ => (relabel_cont σ).measurable.aemeasurable)]
    simp only [invariant_map h]
  rw [h₂]

theorem invariant_origin [Nonempty L] : Invariant (trivialLaw L) := by
  intro σ f _
  change (∫ u, f (relabel σ u) ∂Measure.dirac (origin L)) =
    ∫ u, f u ∂Measure.dirac (origin L)
  rw [integral_dirac,integral_dirac]
  rfl

theorem invariant_reveal [Nonempty L] [DecidableEq L] : Invariant (reveal L) := by
  intro σ f _
  have he (a : L) : relabel σ (vertex a) = vertex (σ.symm a) := by
    apply Subtype.ext
    funext i
    simp [relabel,vertex,Equiv.symm_apply_eq]
  rw [reveal_int,reveal_int]
  simp only [he]
  rw [Equiv.sum_comp σ.symm (fun a => f (vertex a))]

namespace Sym
variable [Nonempty L] (S : Sym L) {k : ℕ}

omit [Nonempty L] in
theorem branch_relabel (v : Children L k) (σ : Perm L) (a : L) :
    S.branch a (relabelAll σ v) = S.branch (σ a) v := rfl

omit [Nonempty L] in
theorem norm_relabel (v : Children L k) (σ : Perm L) :
    S.norm (relabelAll σ v) = S.norm v := by
  simp only [norm,branch_relabel]
  rw [Equiv.sum_comp σ (fun a => S.branch a v)]

theorem root_relabel (v : Children L k) (σ : Perm L) :
    S.root (relabelAll σ v) = relabel σ (S.root v) := by
  apply Subtype.ext
  funext a
  simp only [root,branch_relabel,norm_relabel,relabel]

theorem bp_invariant {μ : Law L} {t : ℝ} (ht : 0 ≤ t) (hm : Centered μ) (h : Invariant μ) :
    Invariant (S.bpLaw ht hm) := by
  intro σ f hf
  change (∫ u, (f ∘ relabel σ) u ∂S.BP t μ) = ∫ u, f u ∂S.BP t μ
  rw [S.bp_int ht hm (hf.comp (relabel_cont σ)),S.bp_int ht hm hf]
  apply tsum_congr
  intro n
  have he := invariant_all h σ n (S.tested_cont hf)
  simp only [tested,S.norm_relabel,S.root_relabel] at he
  simp only [Function.comp_apply,he]

end Sym
end Astra

module
public import Visibility.Contiguity
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
variable {Θ Y : Type*} [TopologicalSpace Θ] [Nonempty Θ] [BaireSpace Θ] [MetricSpace Y]
    {P : Θ → GraphLaw} {Q : GraphLaw} {y : Y} {T : Statistic Y}

/-- Probability of every fixed finite graph test is continuous in the index. -/
def ContinuousExperiment (P : Θ → GraphLaw) : Prop :=
  ∀ n, ∀ A : Graph n → Prop, Continuous (fun θ => prob (P θ n) A)

/-- An open set on which the same tests work at the same sizes. -/
def UniformDetection (P : Θ → GraphLaw) (Q : GraphLaw) (ε : ℝ) :=
  ∃ A : Test, Vanishes Q A ∧ ∃ U : Set Θ, IsOpen U ∧ U.Nonempty ∧
    ∃ N : ℕ, ∀ θ ∈ U, ∀ n ≥ N, 1-ε ≤ prob (P θ n) (A n)

theorem eventually_far {R : GraphLaw} {z : Y} {a ε : ℝ} (hz : Consistent R T z)
    (ha : a < dist z y) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1-ε ≤ prob (R n) (fun g => a < dist (T n g) y) := by
  have hp := half_pos (sub_pos.mpr ha)
  filter_upwards [(hz _ hp).eventually_lt_const hε] with n hn
  let A := fun g => a < dist (T n g) y
  have hs : prob (R n) (fun g => ¬ A g) ≤ ε := by
    apply le_trans _ hn.le
    apply prob_mono
    intro g hg
    change ¬ a < dist (T n g) y at hg
    have hh := dist_triangle z (T n g) y
    rw [dist_comm z (T n g)] at hh
    linarith
  rw [prob_compl] at hs
  change 1-ε ≤ prob (R n) A
  linarith

theorem uniform_separation (hc : ContinuousExperiment P) (hq : Consistent Q T y)
    {f : Θ → Y} (hf : ∀ θ, Consistent (P θ) T (f θ)) (hne : ∀ θ, f θ ≠ y)
    {ε : ℝ} (hε : 0 < ε) : UniformDetection P Q ε := by
  let a := fun k : ℕ => (1:ℝ)/((k:ℝ)+1)
  have ha (k) : 0 < a k := by unfold a; positivity
  let A := fun k n g => a k < dist (T n g) y
  let S := fun r : ℕ × ℕ => {θ : Θ | ∀ n ≥ r.2, 1-ε ≤ prob (P θ n) (A r.1 n)}
  have hs (r) : IsClosed (S r) := by
    unfold S
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro n
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (hc _ _)
  have hu : (⋃ r, S r) = Set.univ := by
    refine Set.eq_univ_of_forall fun θ => ?_
    have hp := dist_pos.mpr (hne θ)
    obtain ⟨k,hk⟩ := exists_nat_gt (1/dist (f θ) y)
    have hl : a k < dist (f θ) y := by
      apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
      linarith [(div_lt_iff₀ hp).mp hk]
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_far (hf θ) hl hε)
    exact Set.mem_iUnion.mpr ⟨(k,N),hN⟩
  obtain ⟨r,h⟩ := nonempty_interior_of_iUnion_of_closed hs hu
  exact ⟨A r.1,hq _ (ha _),interior (S r),isOpen_interior,h,r.2,
    fun _ hθ => interior_subset hθ⟩

end NoFinest
end Visibility

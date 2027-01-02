module
public import Visibility.GroupsRules
public import Visibility.FlatInformation
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The comparison of a network with its visible quotient, from the exchange of
one slot for density. -/

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] (M : SBM L) {t r : ℝ}

/-- Between two densities there is one with a single maximizing law. -/
theorem single_between (ht : 0 < t) (hr : t < r) :
    ∃ T : ℝ, t < T ∧ T < r ∧ ∀ b : M.Domain, M.Maximizes T b.val → b = M.leftLaw T := by
  let g : ℝ → ℝ := fun T => M.H (M.leftLaw (max T t)).val
  have hg : Monotone g := by
    intro a b h
    rcases (max_le_max_right t h).eq_or_lt with he | he
    · simp only [g,he,le_refl]
    · exact M.H_mono (M.left_increasing (ht.trans_le (le_max_right a t)) he)
  have hcount : Set.Countable {x | ¬ContinuousAt g x} := hg.countable_not_continuousAt
  obtain ⟨T,hT,htT,hTr⟩ := (Set.Countable.dense_compl ℝ hcount).exists_between hr
  have hc : ContinuousAt g T := not_not.mp hT
  have hT₀ := ht.trans htT
  refine ⟨T,htT,hTr,fun b hb => ?_⟩
  have h₁ : M.H (M.rightLaw T).val ≤ M.H (M.leftLaw T).val := by
    have h₂ : Tendsto g (𝓝[>] T) (𝓝 (g T)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h₃ : g T = M.H (M.leftLaw T).val := by simp only [g,max_eq_left htT.le]
    rw [h₃] at h₂
    refine ge_of_tendsto h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : T < s := hs
    simp only [g,max_eq_left (htT.trans hs').le]
    exact M.H_mono (M.right_left hT₀ hs')
  have h₄ := M.left_le hT₀ hb
  have h₅ : M.H b.val ≤ M.H (M.leftLaw T).val :=
    ((M.le_topH hT₀.le hb).trans_eq (M.right_top hT₀).2.symm).trans h₁
  exact (Subtype.ext (M.ordered_H_eq hT₀ (M.left_max hT₀).1 hb.1 h₄
    (le_antisymm (M.H_mono h₄) h₅))).symm

variable [DecidableEq C] {M} {π : Grouping L C}

omit [Fintype C] [DecidableEq C] in
/-- The classes are the same between two densities with the same classes. -/
theorem classes_between {T : ℝ} (ht : 0 < t) (h₁ : t ≤ T) (h₂ : T ≤ r)
    (hl : M.Classes π (M.leftLaw t).val) (hr : M.Classes π (M.leftLaw r).val) :
    M.Classes π (M.leftLaw T).val := by
  intro a b
  rcases h₁.eq_or_lt with h₁ | h₁
  · rw [← h₁]; exact hl a b
  rcases h₂.eq_or_lt with h₂ | h₂
  · rw [h₂]; exact hr a b
  exact ⟨fun h => M.left_refines _ _ (ht.trans h₁) h₂ a b ((hr a b).mp h),
    fun h => (hl a b).mpr (M.left_refines _ _ ht h₁ a b h)⟩

end SBM

namespace Route
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {t : ℝ}

/-- The comparison follows from the exchange below densities with a single
maximizing law, when the classes do not change just above the density. -/
theorem visible_between
    (hE : ∀ T s θ l : ℝ, 0 < s → 0 < θ → s+θ < T → l ∈ Set.Ioo (0:ℝ) 1 →
      (∀ b : M.Domain, M.Maximizes T b.val → b = M.leftLaw T) →
      (∀ T' ∈ Set.Icc s T, M.Classes π (M.leftLaw T').val) → Exchange M π T s θ l)
    {r : ℝ} (ht : 0 < t) (hr : t < r) (hπ : ∀ s ∈ Set.Ioo t r, M.Classes π (M.leftLaw s).val) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨T,htT,hTr,hT⟩ := M.single_between ht hr
  let D := (T-t)/4
  have hD : 0 < D := by simp only [D]; linarith
  have hDe : T = t+4*D := by simp only [D]; ring
  let s := t+D
  have hs : 0 < s := by positivity
  let l := 4*s/(4*s+D)
  have hl₁ : l ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hlast : s ≤ (T-(t+3*D))*l/(4*(1-l)) := by
    have h₁ : 1-l = D/(4*s+D) := by simp only [l]; field_simp; ring
    have h₂ : (T-(t+3*D))*l/(4*(1-l)) = s := by
      rw [h₁,hDe]
      simp only [l]
      field_simp
      ring
    exact h₂.ge
  have hts : t < s := lt_add_of_pos_right _ hD
  have hE' := hE T s D l hs hD (by simp only [s]; linarith) hl₁ hT fun T' hT' =>
    hπ T' ⟨hts.trans_le hT'.1,hT'.2.trans_lt hTr⟩
  obtain ⟨S,μ,hμ,A,m,hk⟩ := reach (rules M π) hs hD (T₀ := t+3*D) (by simp only [s]; linarith)
    (by linarith) hl₁ hlast hE'
  have hb := finish S.hz hs hk
  have hh := M.reverse_kl (M.quotient π) ht hts hb
  exact ⟨hh.1,hh.2,M.mutual_of_kl (M.quotient π) ht hts hb⟩

end Route
end Visibility

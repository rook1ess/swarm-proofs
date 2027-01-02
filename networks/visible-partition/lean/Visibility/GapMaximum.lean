module
public import Visibility.GapBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace FieldParameters
open Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {T c : ℝ}
    {Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FieldParameters M T c Z) (W : Side L Y) {n : ℕ} [NeZero n]
    {a t : ℝ}

theorem compact_maximum {X : Type*} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) {p v : X → ℝ} (hp : Continuous p) (hv : Continuous v)
    (f : ℝ → ℝ) (c a : ℝ) (h : ∀ x ∈ S, a ≤ p x → ContinuousAt f (p x))
    (x : X) (hx : x ∈ S) (ha : a ≤ p x) :
    ∃ y ∈ S, a ≤ p y ∧ ∀ z ∈ S, a ≤ p z →
      v z - f (p z) - c*p z ≤ v y - f (p y) - c*p y := by
  have hk := hc.inter_right (isClosed_le (continuous_const (y := a)) hp)
  have hd : ContinuousOn (f ∘ p) (S ∩ {z | a ≤ p z}) :=
    fun z hz => (h z hz.1 hz.2).comp_continuousWithinAt hp.continuousWithinAt
  obtain ⟨y,hy,he⟩ := hk.exists_isMaxOn ⟨x,hx,ha⟩ ((hv.continuousOn.sub hd).sub
    ((continuous_const (y := c)).mul hp).continuousOn)
  exact ⟨y,hy.1,hy.2,fun z hz h' => he (a := z) ⟨hz,h'⟩⟩

omit [DecidableEq L] in
theorem max_general (M : SBM L) (c : ℝ) (f : ℝ → ℝ)
    (hsm : ∀ u ∈ Set.Ioc 0 T, ContinuousAt f u)
    (ha : 0 < a) (ht : t ∈ Set.Icc a T) (x : M.Domain)
    (hx : W.Steady M (ha.le.trans ht.1) x) :
    ∃ u ∈ Set.Icc a T, ∃ hu : 0 < u, ∃ y : M.Domain,
      W.Steady M hu.le y ∧ ∀ s, ∀ hs : 0 < s, s ∈ Set.Icc a T → ∀ z : M.Domain,
      W.Steady M hs.le z → W.potential M s z.val - f s - c*s ≤ W.potential M u y.val - f u - c*u := by
  have hp : Continuous (fun z : M.Band T => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨z,hz,he,h⟩ := compact_maximum (W.steady_compact M T) hp (W.potential_joint M T)
    f c a (fun z _ he => hsm z.1.val ⟨ha.trans_le he,z.1.property.2⟩)
    (⟨t,ha.le.trans ht.1,ht.2⟩,x) hx ht.1
  refine ⟨z.1.val,⟨he,z.1.property.2⟩,ha.trans_le he,z.2,hz,?_⟩
  intro s hs hs' y hy
  exact h (⟨s,hs.le,hs'.2⟩,y) hy hs'.1

theorem cap_step (hT : 0 < T) (hc : 0 < c) {B : ℝ} (hB : 0 < B)
    (hsm : ∀ u ∈ Set.Ioc 0 T, Small (u/n) P.b)
    (hgrad : ∀ u ∈ Set.Ioc 0 T, M.H (P.law W u n) ≤ P.grad W u n + P.α +
      P.S.card * (6*P.α) + 2*P.δ)
    (hfield : ∀ v ∈ P.S, ∀ u, ∀ hu : 0 < u, u ≤ T → ∀ y,
      (W.append (P.extra v)).Steady M hu.le y →
      P.gap (W.append (P.extra v)) n u y ≤ B + P.η*P.α)
    (ht : 0 < t) (htT : t ≤ T) (x : M.Domain) (hx : W.Steady M ht.le x) :
    P.gap W n t x ≤ B := by
  obtain ⟨a,ha,haT,he⟩ := endpoint_bound (M := M) W hT hB
  have hl (u : ℝ) (hu : 0 < u) (h : u ≤ a) (y : M.Domain) : P.gap W n u y ≤ B := by
    have h₀ := he u ⟨hu,h⟩ y
    have h₁ := P.base_lower W (hsm u ⟨hu,h.trans haT⟩)
    unfold gap
    linarith [mul_pos hc hu]
  by_cases h : t ≤ a
  · exact hl t ht h x
  obtain ⟨u,hu,hp,y,hy,hmax⟩ := max_general W M c (fun u => P.value W u n)
    (fun u hu => (P.deriv W (hsm u hu)).continuousAt) ha ⟨(not_le.mp h).le,htT⟩ x hx
  apply (hmax t ht ⟨(not_le.mp h).le,htT⟩ x hx).trans
  by_cases hh : u ≤ a
  · exact hl u hp hh y
  by_contra! he'
  apply P.no_contact W ha (not_le.mp hh) hp (hsm u ⟨hp,hu.2⟩) (hgrad u ⟨hp,hu.2⟩) hy
  · exact fun s hs hs' => hmax s hs ⟨hs'.1.le,hs'.2.le.trans hu.2⟩
  · exact fun v hv z hz => (hfield v hv u hp hu.2 z hz).trans (add_le_add he'.le le_rfl)

end FieldParameters
end Visibility

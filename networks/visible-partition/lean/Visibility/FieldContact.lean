module
public import Visibility.FiniteComparison

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
theorem slope_from_below {f : ℝ → ℝ} {a t r B : ℝ} (ha : a < t)
    (h : HasDerivAt f r t)
    (hb : ∀ s ∈ Set.Ioo a t, f t - f s ≤ (t-s)*B) : r ≤ B := by
  apply le_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [slope_comm,slope_def_field,div_le_iff₀ (sub_pos.mpr hs.2),mul_comm]
  exact hb s hs

namespace FieldParameters
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {T c : ℝ}
    {Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FieldParameters M T c Z) (W : Side L Y) {t a : ℝ} {n : ℕ} [NeZero n]

def gap (n : ℕ) [NeZero n] (t : ℝ) (x : M.Domain) :=
  W.potential M t x.val - P.value W t n - c*t

theorem contact_slope (ha : 0 < a) (hat : a < t) (ht : 0 < t) (sm : Small (t/n) P.b)
    {x : M.Domain} (hx : W.Steady M ht.le x)
    (hm : ∀ s, ∀ hs : 0 < s, s ∈ Set.Ioo a t → ∀ y, W.Steady M hs.le y →
      P.gap W n s y ≤ P.gap W n t x) :
    P.grad W t n ≤ M.H x.val - c := by
  apply slope_from_below hat (P.deriv W sm)
  intro s hs
  have hs' := ha.trans hs.1
  obtain ⟨y,hy,h⟩ := W.steady_below M hs' ht hs.2.le hx
  have h' := hm s hs' hs y hy
  unfold gap at h'
  linarith

theorem contact_field (ht : 0 < t) (sm : Small (t/n) P.b)
    {x : M.Domain} (hx : W.Steady M ht.le x)
    (hm : ∀ v ∈ P.S, ∀ y, (W.append (P.extra v)).Steady M ht.le y →
      P.gap (W.append (P.extra v)) n t y ≤ P.gap W n t x + P.η*P.α) :
    M.H x.val ≤ M.H (P.law W t n) + (3*P.α + 2*P.δ) := by
  apply M.grid_H P.grid
  intro v hv
  obtain ⟨y,hy,h⟩ := W.gain_bit M P.se (fun a i => (P.box a i).2) ht.le hx v
  have hs := hm v hv y hy
  have he := P.extra_bound W sm v hv
  apply le_of_mul_le_mul_left _ P.se.pos
  unfold gap extra at *
  linarith

theorem no_contact (ha : 0 < a) (hat : a < t) (ht : 0 < t) (sm : Small (t/n) P.b)
    (hc : M.H (P.law W t n) ≤ P.grad W t n + P.α + P.S.card * (6*P.α) + 2*P.δ)
    {x : M.Domain} (hx : W.Steady M ht.le x)
    (hm : ∀ s, ∀ hs : 0 < s, s ∈ Set.Ioo a t → ∀ y, W.Steady M hs.le y →
      P.gap W n s y ≤ P.gap W n t x)
    (hp : ∀ v ∈ P.S, ∀ y, (W.append (P.extra v)).Steady M ht.le y →
      P.gap (W.append (P.extra v)) n t y ≤ P.gap W n t x + P.η*P.α) : False := by
  linarith [P.contact_slope W ha hat ht sm hx hm,P.contact_field W ht sm hx hp,P.slack]

end FieldParameters
end Visibility

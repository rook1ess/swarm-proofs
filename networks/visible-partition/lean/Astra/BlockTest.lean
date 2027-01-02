module

public import Astra.AxisCost

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type} [Fintype L]
    {f : Msg L → ℝ} {d : Msg L → Msg L → ℝ} {μ ν : Law L}

theorem HasChord.scale (h : HasChord f d) (c : ℝ) :
    HasChord (fun x => c*f x) (fun x y => c*d x y) := by
  simpa only [zero_mul,add_zero] using h.combo h c 0

theorem zero_chord : HasChord (fun _ : Msg L => (0:ℝ)) (fun _ _ => 0) := by
  simpa only [zero_mul] using (purity_chord (L := L)).scale 0

namespace Sym
variable [Nontrivial L] (S : Sym L) {R : ℝ}

def light (ν μ : Law L) (R : ℝ) (x y : Msg L) :=
  R*gapEval ν μ (S.rem x y) < gapEval ν μ purity * chordSq x y

theorem block_test (hr : Refines μ ν) (_hR : 0 < R)
    (G : Frame L → Prop)
    (hg : ∀ a b, G a → G b → S.strength*S.lower/2 ≤ S.axisPair a b) :
    ∃ (f : Msg L → ℝ) (d : Msg L → Msg L → ℝ),
    HasChord f d ∧ (∀ u v, 0 ≤ d u v) ∧ R*gapEval ν μ f ≤ S.blockCost*gapEval ν μ purity ∧
      ∀ u v (h : 0 < chordSq u v), G (u,along u v h) → S.light ν μ R u v → chordSq u v ≤ d u v := by
  by_cases he : ∃ x y, ∃ h : 0 < chordSq x y, G (x,along x y h) ∧ S.light ν μ R x y
  · obtain ⟨x,y,h,hg',hv⟩ := he
    let c := S.blockCost/chordSq x y
    have hc : 0 ≤ c := (div_pos S.blockCost_pos h).le
    refine ⟨_,_,(S.rem_chord x y).scale c,fun u v =>
      mul_nonneg hc (S.crossRem_nonneg x y u v),?_,?_⟩
    · rw [(linear_gap ν μ).scale (S.rem_chord x y).cont]
      unfold light at hv
      have hh := mul_le_mul_of_nonneg_left hv.le hc
      have hq : c*chordSq x y = S.blockCost := div_mul_cancel₀ _ h.ne'
      calc
        _ = c*(R*gapEval ν μ (S.rem x y)) := by ring
        _ ≤ _ := hh
        _ = _ := by rw [mul_left_comm, hq,mul_comm]
    · intro u v k hu _
      unfold c
      rw [div_mul_eq_mul_div,le_div_iff₀ h,mul_comm (chordSq u v)]
      exact S.near_axis x y u v h k (hg _ _ hg' hu)
  · refine ⟨_,_,zero_chord,fun _ _ => le_rfl,?_,?_⟩
    · rw [gap_const,mul_zero]
      exact mul_nonneg S.blockCost_pos.le (purity_mono hr)
    · exact fun x y h hg' hv => False.elim (he ⟨x,y,h,hg',hv⟩)

end Sym
end Astra

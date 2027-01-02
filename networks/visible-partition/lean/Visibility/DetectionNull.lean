module
public import Visibility.DetectionPower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net

def margin (j : ℕ) (τ s : ℝ) := τ/2/(Net.unit j*s)

theorem margin_pos (j : ℕ) {τ s : ℝ} (ht : 0 < τ) (hs : 0 < s) :
    0 < margin j τ s := div_pos (half_pos ht) (mul_pos (unit_pos j) hs)

end Net

namespace SBM
open Net Holdout
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (π : Grouping L C) {j w : ℕ} {t s u τ d b ε : ℝ}

/-- If a test succeeds, outside a uniformly rare event the actual
label responses of its chosen mark are separated and the spread inside
a prescribed merge is small. No hypothesis on the candidate label count. -/
theorem selection_bound (J : Type*) [Fintype J] [DecidableEq J] (j : ℕ)
    (hw : 0 < w) (hs : 0 < s) (hu : 0 < u) (hut : u < t)
    (hr : ∀ k m : ℕ, 0 < m → k = w*m → u/(↑(k+m:ℕ):ℝ) = s/k)
    (hd : 0 < d) (hb : 1 ≤ b) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)] [NeZero m],
      ∀ M ∈ box L d b ∩ mergeSet π t,
      ∀ A : Sample (w*m) L × Batch L (w*m) m → Prop,
        (∀ z, A z → result J j τ z ∧
          (let h := selectedMark (Net.choice J j τ) z
           M.markSpread π h z.1.1 ≤ margin j τ s/8 → ¬ M.Packed (j+1) (margin j τ s) h z.1.1)) →
        prob (M.splitLaw s (w*m) m) A ≤ ε := by
  let γ := margin j τ s/8
  have hγ : 0 < γ := div_pos (margin_pos j hτ hs) (by norm_num)
  let η := τ/2/4^j
  have hη : 0 < η := by unfold η; positivity
  have ht' : 4^j*η ≤ τ/2 := (mul_div_cancel₀ _ (by positivity : (4:ℝ)^j ≠ 0)).le
  filter_upwards [fit_small (L := L) J j hw hs hb hη (half_pos hε),
    adaptive_spread π hd b hu hut w hw hr (mul_pos hγ (half_pos hε))] with m hf hg
  intro ik im M hM A hA
  let X : Adaptive (w*m) m := Net.choice J j τ
  let F := fun z : Sample (w*m) L × Batch L (w*m) m => M.markSpread π (selectedMark X z) z.1.1
  let E := M.badFit (k := w*m) (m := m) j s η J
  let P := M.splitLaw s (w*m) m
  have h₁ : prob P E ≤ ε/2 := @hf ik im M (fun i l => (hM.1.2 i l).2)
  have h₂ : P.expect F ≤ γ*(ε/2) := @hg ik M hM X
  have he : γ*(prob P A - prob P E) ≤ P.expect F := by
    apply validate_bound P hγ (fun _ => M.markSpread_nonneg π _ _)
    intro z hz hv hf'
    exact (hA z hz).2 hv (M.passed_packed hs ht' hf' (hA z hz).1)
  change prob P A ≤ ε
  linarith only [le_of_mul_le_mul_left (he.trans h₂) hγ,h₁]

theorem detection_null (J : Type*) [Fintype J] [DecidableEq J]
    (hw : 0 < w) (hs : 0 < s) (hu : 0 < u) (hut : u < t)
    (hr : ∀ k m : ℕ, 0 < m → k = w*m → u/(↑(k+m:ℕ):ℝ) = s/k)
    (hd : 0 < d) (hb : 1 ≤ b) (hτ : 0 < τ) (hε : 0 < ε)
    (hj : Fintype.card C ≤ j) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)] [NeZero m],
      ∀ M ∈ box L d b ∩ mergeSet π t, prob (M.splitLaw s (w*m) m) (result J j τ) ≤ ε := by
  filter_upwards [selection_bound π J j hw hs hu hut hr hd hb hτ hε] with m hm
  intro ik im M hM
  apply @hm ik im M hM
  refine fun z hz => ⟨hz,fun he hp => ?_⟩
  have := M.count_packed π (margin_pos j hτ hs) he hp
  omega

theorem wrong_mark (ρ : Grouping L (Fin (j+1))) (J : Type*) [Fintype J] [DecidableEq J]
    (hw : 0 < w) (hs : 0 < s) (hu : 0 < u) (hut : u < t)
    (hr : ∀ k m : ℕ, 0 < m → k = w*m → u/(↑(k+m:ℕ):ℝ) = s/k)
    (hd : 0 < d) (hb : 1 ≤ b) (hτ : 0 < τ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)] [NeZero m],
      ∀ M ∈ box L d b ∩ mergeSet ρ t,
        prob (M.splitLaw s (w*m) m) (fun z => result J j τ z ∧
          ¬ M.Separated ρ (margin j τ s/2) (selectedMark (Net.choice J j τ) z) z.1.1) ≤ ε := by
  filter_upwards [selection_bound ρ J j hw hs hu hut hr hd hb hτ hε] with m hm
  intro ik im M hM
  apply @hm ik im M hM
  exact fun z hz => ⟨hz.1,fun he hp => hz.2 (M.all_packed ρ (margin_pos j hτ hs) he hp)⟩

end SBM
end Visibility

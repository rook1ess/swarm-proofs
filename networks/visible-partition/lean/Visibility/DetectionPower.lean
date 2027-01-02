module
public import Visibility.ScaleList
public import Visibility.ValidationLimit
public import Visibility.SpreadCount

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout

namespace Net
variable (J : Type*) [Fintype J] (j : ℕ) (τ : ℝ) {k m : ℕ} [NeZero k] [NeZero m]

def result {L : Type*} (z : Sample k L × Batch L k m) :=
  passes j τ (proposals J (j+1) z.1.2) (leaves z.2)

def choice : Adaptive k m := fun g v => winner j τ (proposals J (j+1) g) v

def accepts (g : Graph (k+m)) :=
  passes j τ (proposals J (j+1) (views k m g).1) (views k m g).2.1

def output (g : Graph (k+m)) := choice J j τ (views k m g).1 (views k m g).2.1

end Net

namespace SBM
open Net
variable {L : Type*} [Fintype L] (M : SBM L)
    {k m j w : ℕ} [NeZero k] [NeZero m] {s u ε τ : ℝ}

theorem accepts_prob (J : Type*) [Fintype J] (j : ℕ) (τ : ℝ)
    (hr : u/(↑(k+m:ℕ):ℝ) = s/k) :
    prob (M.law (k+m) u) (accepts (k := k) (m := m) J j τ) =
      prob (M.splitLaw s k m) (result J j τ) := by
  rw [prob,← M.marginal,prob,splitLaw,expect_bind]
  exact M.train_holdout hr (fun z v => hit (result J j τ) (z,v))

theorem power [DecidableEq L] (hw : 0 < w) (hs : 0 < s)
    (π : Grouping L (Fin (j+1))) (hl : M.Classes π (M.leftLaw s).val) :
    ∃ T : ℝ, 0 < T ∧ ∀ τ, τ ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ [NeZero (w*m)] [NeZero m],
        1 - prob (M.splitLaw s (w*m) m) (result L j τ) ≤ ε := by
  have : Nonempty L := M.inhabited
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ M.prior.weight Finset.univ_nonempty
  let p := M.prior.weight a
  have hp : 0 < p := M.full _
  obtain ⟨_,b,_,hb,hu⟩ := M.two_sided_bound
  obtain ⟨d,hd,h⟩ := M.proposals_good hs π hl
  let V := Real.exp (-(Net.unit j*s*b))*(Net.unit j*s*d)
  let T := p * ((V/2)^2)^j / 2
  have hT : 0 < T := by
    have h' := unit_pos j
    unfold T V
    positivity
  let η := T / 4^j
  have hη : 0 < η := by unfold η; positivity
  refine ⟨T,hT,fun τ hτ ε hε => ?_⟩
  filter_upwards [(scaled_size hw).eventually (h _ (half_pos hε)),
    fit_small (L := L) L j hw hs hb hη (half_pos hε)] with m ht hf
  intro ik im
  let U := proposals (n := w*m) L (j+1)
  let A := M.packEvent (j+1) d U
  let P := M.splitLaw s (w*m) m
  let F := M.badFit (k := w*m) (m := m) j s η L
  have h₁ : prob P F ≤ ε/2 := @hf ik im M (fun i l => (hu i l).2)
  have h₂ : prob P (fun z => ¬ A z.1) ≤ ε/2 := by
    rw [prob_compl,train_prob]
    exact @ht ik
  have hz : τ + 4^j*η ≤ p * ((V/2)^2)^j := by
    have hq : 4^j*η = T := mul_div_cancel₀ _ (by positivity)
    rw [hq]
    unfold T at *
    linarith
  rw [← prob_compl]
  apply le_trans _ ((prob_union P F (fun z => ¬ A z.1)).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
  apply prob_mono
  intro z he
  by_cases h' : F z
  · exact Or.inl h'
  have hc : M.accurate j s η (U z.1.2) z.1.1 (leaves z.2) := not_not.mp h'
  exact Or.inr (fun ha' => he (M.accepts_packed hs (fun i l => (hu i l).2) hd
    (fun i => ha i (Finset.mem_univ _)) hz hc ha'))

end SBM
end Visibility

module
public import Visibility.MarkPosterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

open Astra.Binary GraphKL Function
variable (M : SBM L) (W : Side L Y) {b d D : ℝ}

theorem decorate (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (F : Graph n → (Fin n → Y) → ℝ) :
    (joint M W t n).expect (fun z => F z.1.2 z.2) =
    ((W.decorated M).joint n t).expect (fun z => F z.2 (Prod.snd ∘ z.1)) := by
  refine Eq.trans ?_ (W.data_mean M sm hu (fun y => F y.2 y.1)).symm
  rw [joint,Model.joint,expect_bind,expect_bind,output_expect]
  apply expect_congr
  intro x
  change (M.channel t x).expect (fun g => ((W.column n).kernel x).expect (F g)) =
    (((W.column n).kernel x).bind (fun _ => M.channel t x)).expect _
  rw [expect_bind,swap_expect]

theorem score_graph (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (y : Fin n → Y) :
    Osc (fun g => score M W t n g y) (fun _ => 4*width d b) := by
  let N := M.network sm (fun a i => (hw a i).2)
  let C := W.column n
  let P := M.iid n
  have he (g : Graph n) :
      score M W t n g y = (N.append C).score P (g,y) - N.score P g := by
    rw [Side.score_append,add_sub_cancel_left]
    rfl
  intro g i a j
  let g₁ := update g i a
  let g₂ := update g i j
  have hs (x) : |N.direct x g₁ - N.direct x g₂| ≤ 2*width d b :=
    M.net_osc hd hd' sm hw x g i a j
  have hu : |(N.append C).score P (g₁,y) - (N.append C).score P (g₂,y)| ≤ 2*width d b := by
    apply Side.score_stable
    intro x
    rw [Side.direct_append,Side.direct_append,add_sub_add_right_eq_sub]
    exact hs x
  change |score M W t n g₁ y - score M W t n g₂ y| ≤ _
  rw [he,he,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  linarith [N.score_stable P hs]

theorem score_changes (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hD : 0 < D) (h : ∀ a y, |W.direct a y| ≤ D) :
    Changes (fun z : Sample n (L × Y) => score M W t n z.2 (Prod.snd ∘ z.1))
      (4*width d b + 2*D) := by
  constructor
  · intro z g i a j
    exact (score_graph M W hd hd' sm hw (Prod.snd ∘ z) g i a j).trans
      (le_add_of_nonneg_right (by positivity))
  intro g z i a j
  dsimp only
  rw [comp_update,comp_update]
  have hw' := width_pos hd sm.hpos
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ 4*width d b by positivity))
  apply Side.score_stable
  intro x
  exact W.column_osc h x (Prod.snd ∘ z) i a.2 j.2

theorem score_variance (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hD : 0 < D) (h : ∀ a y, |W.direct a y| ≤ D) (hn : 0 < (n:ℝ)) :
    let c := 4*width d b + 2*D
    (joint M W t n).expect (fun z =>
      (score M W t n z.1.2 z.2 - averageScore M W t n)^2) ≤
      n*(t*b*c^2+(t*b*c+c)^2) := by
  intro c
  have hc : 0 ≤ c := by have := width_pos hd sm.hpos; unfold c; positivity
  have hv := (W.decorated M).joint_variance hn sm (fun a i => (hw a.1 i.1).2) hc
    (score_changes M W hd hd' sm hw hD h)
  have he := (decorate M W sm (fun a i => (hw a i).2) (score M W t n)).symm.trans
    (score_mean M W t n)
  rw [covariance_centered,he] at hv
  rw [decorate M W sm (fun a i => (hw a i).2) (fun g y =>
    (score M W t n g y - averageScore M W t n)^2)]
  simpa only [sq] using hv

end NoisyBit
end Visibility

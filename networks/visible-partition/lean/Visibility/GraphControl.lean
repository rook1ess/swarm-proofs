module
public import Visibility.GradientControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

def tilted {n : ℕ} (t : ℝ) (a c : L) := M.kernel a c/(1-t/n*M.kernel a c)

def edgeFeature (t : ℝ) (e : Edge n) (x : Labels n L) :=
  tilted M (n := n) t (x e.val.1) (x e.val.2)

def edgeBudget (t d b : ℝ) (n : ℕ) := cost (edgeFeature M (n := n) t) (8*(t/n*(2*b)/d^2))

include hd sm hw in
theorem tilted_range (a c : L) :
    tilted M (n := n) t a c ∈ Set.Icc d (2*b) := by
  have hb := sm.hpos
  have hp := hd.trans_le (hw a c).1
  have hu := sm.bound (hw a c).2
  have hv := mul_pos sm.pos hp
  have hh := (hw a c).2
  have hz : 0 < 1-t/n*M.kernel a c := by linarith
  unfold tilted
  constructor
  · apply (hw a c).1.trans
    exact (le_div_iff₀ hz).mpr (mul_le_of_le_one_right hp.le (by linarith))
  · rw [div_le_iff₀ hz]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hu hb.le]

include hd sm hw in
theorem graph_change (i : Edge n) (y : Graph n) (he : y i = false) (x : Labels n L) :
    (M.channel t x).weight (toggle i y) =
      (M.channel t x).weight y * (t/n*edgeFeature M t i x) := by
  rw [Model.channel_eq,edgeFeature,tilted,← mul_div_assoc]
  exact trial_odds (valid sm ((M.edge_box hw).bounded hd) x) y i he

include hd in
theorem graph_controls :
    Controls (M.network sm (fun s j => (hw s j).2)) A (edgeBudget M t d b n) := by
  apply binary_control A _ sm.pos hd _ (graph_change M hd sm hw)
  · intro x
    exact ⟨_,M.law_product t x⟩
  · exact fun i x => tilted_range M hd sm hw _ _

end MarkFlow
end Visibility

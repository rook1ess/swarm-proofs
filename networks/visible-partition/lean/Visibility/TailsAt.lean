module
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The stability of the class posteriors at one network. The tolerance depends on
neither the thickness of the layer nor the channel. -/

namespace SBM
open MarkFlow Tails
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty L] [Nonempty C]

/-- A further thin layer of noisy classes moves the class posteriors by little if
the layer before it gives almost the same information per mark as a much thicker
one. -/
theorem stable_at (M : SBM L) (π : Grouping L C) : StableAt.{u,v} M π := by
  intro T ε hT hε
  have hsc := MarkFlow.scale_pos C
  let θ := MarkFlow.scale C^2/4*ε
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ/16,min (1/2) (θ/48),by positivity,
    ⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩,?_⟩
  intro D hD v hv₀
  obtain ⟨c,hc,h⟩ := thin_tail.{u,v} M π.val (r := v*min (1/2) (θ/48)) hT hD hε
    (mul_pos hv₀.1 (lt_min (by norm_num) (by positivity)))
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn _ t ht Y _ W hW hv hz hgap u hu huz
  exact hn t ht W hW hv hz hu le_rfl huz le_rfl hgap

end SBM
end Visibility

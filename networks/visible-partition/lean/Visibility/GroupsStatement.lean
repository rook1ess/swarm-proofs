module
public import Visibility.EntropyLower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open scoped SBM
variable {L : Type*} [Fintype L] {Y : Type} [Fintype Y]

/-- The upper half of the limit of the relative entropy per vertex, for a graph
where every vertex also carries an independent output of a fixed finite channel.
The lower half is `Side.observed_lower`. The threshold may depend on everything. -/
def UpperLimit (W : Side L Y) (M : SBM L) : Prop :=
  ∀ ⦃t ε : ℝ⦄ (ht : 0 < t), 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ x : M.Domain, W.Steady M ht.le x ∧
      W.observedKL M t n ≤ W.potential M t x.val + ε

end Side
end Visibility

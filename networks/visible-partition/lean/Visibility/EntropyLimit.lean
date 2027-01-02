module
public import Visibility.EntropyLower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- For the original undirected Bernoulli SBM, the KL density relative to
independent Bernoulli(t/n) edges converges to the BP variational value. -/
theorem entropy_limit (ht : 0 < t) :
    Tendsto (fun n => M.entropy n t) atTop (𝓝 (M.F t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [M.entropy_upper ht (half_pos hε),M.entropy_lower ht (half_pos hε)] with n hu hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hl t ⟨ht,le_rfl⟩]

end SBM
end Visibility

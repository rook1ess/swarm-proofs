module
public import Visibility.EntropyTruncation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Truncation
variable {L C I : Type*} [Fintype L] [Fintype C] [Fintype I]
  (M : SBM L) (N : SBM C) {t ε B T : ℝ}

/-- The exceptional posterior mass need only be O(1/n). The conclusion
is an ordinary, untruncated relative entropy bound. -/
theorem truncated_kl (ht : 0 < t) (E : ∀ n, Labels n L → Labels n L → Prop)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hs : ∀ᶠ n in atTop, n*M.replicated n t (E n) ≤ B)
    (hm : ∀ᶠ n in atTop,
      partialMoment (M.iid n) (M.channel t) (N.law n t) (E n) ≤ T) :
    BoundedKL (observe M t) (observe N t) := by
  obtain ⟨V,hV,hv⟩ := M.ratio_variance N ht
  refine ⟨2*(T+V+B),by positivity,?_⟩
  filter_upwards [M.graph_full ht,N.graph_full ht,hs,hm,hv,eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*B))] with
    n hp hq he h' hv' hn hn'
  refine ⟨hp,hq,Truncation.remove hp hq (Nat.cast_pos.mpr hn)
    (bad (M.iid n) (M.channel t) (E n)) (bad_range _ _ _) hv' he hn' ?_⟩
  exact (partial_eq (M.iid n) (M.channel t) (E n) hq).le.trans h'

def excess (f h : I → L → ℝ) (ε : ℝ) (n : ℕ) (x y : Labels n L) :=
  ∃ i, ε < crossOverlap (f i) (h i) x y

theorem local_second_kl (ht : 0 < t) (f h : I → L → ℝ)
    (hz : ∀ i, energy (f i) (M.rightLaw t).val = 0)
    (he : 0 < ε) (hT : 0 ≤ T)
    (hm : ∀ᶠ n in atTop, partialMoment (M.iid n) (M.channel t)
      (N.law n t) (excess f h ε n) ≤ T) :
    BoundedKL (observe M t) (observe N t) := by
  obtain ⟨C,hC,hv⟩ := M.replica_tails f h ht (s := fun _ => t) tendsto_const_nhds hz he
  exact M.truncated_kl N ht _ hC hT hv hm

theorem class_truncation [DecidableEq C] (π : Grouping L C) (ht : 0 < t)
    (hr : M.Classes π (M.rightLaw t).val) (f h : I → L → ℝ)
    (hz : ∀ i, ¬ M.Signal π (f i)) (he : 0 < ε) (hT : 0 ≤ T)
    (hm : ∀ᶠ n in atTop, partialMoment (M.iid n) (M.channel t)
      ((M.quotient π).law n t) (excess f h ε n) ≤ T) :
    BoundedKL (observe M t) (observe (M.quotient π) t) := by
  apply M.local_second_kl _ ht f h _ he hT hm
  intro i
  have h₀ := M.energy_signal π ht (M.right_max ht).1 hr (f i)
  exact le_antisymm (le_of_not_gt fun hx => hz i (h₀.mp hx)) (energy_nonneg _ _)

end SBM
end Visibility

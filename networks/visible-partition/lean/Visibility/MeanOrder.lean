module
public import Visibility.PosteriorPool

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Pin
namespace Pin
variable {X L Y : Type*} [Fintype X] [Fintype L] [DecidableEq L] [Fintype Y]
    (P : FiniteLaw X) (K : X → FiniteLaw Y)

theorem msg_jensen {f : Msg L → ℝ} (hf : Supported f) (V : X → L) :
    f (message P V) ≤ condition K (fun Q => f (message Q V)) P := by
  obtain ⟨c,hc,h⟩ := hf.2 (message P V)
  rw [← hc,msg_sum,← replica_marginal P K]
  exact expect_mono _ fun y => (msg_sum (P.posterior K y) V c).symm.le.trans (h _)

theorem empirical_jensen {n : ℕ} [NeZero n] (P : FiniteLaw (Labels n L))
    (K : Labels n L → FiniteLaw Y) {f : Msg L → ℝ} (hf : Supported f) :
    ∫ u, f u ∂(SBM.emp P).toMeasure ≤
    condition K (fun Q => ∫ u, f u ∂(SBM.emp Q).toMeasure) P := by
  simp only [SBM.emp,condition,empirical_eval _ _ _ hf.1]
  rw [swap_expect (P.output K)]
  exact expect_mono _ fun _ => msg_jensen P K hf _

end Pin

namespace Side
variable {L Y Z : Type*} [Fintype L] [Fintype Y] [Fintype Z] [DecidableEq L]
    (W : Side L Y) (V : Side L Z) (M : SBM L) (t : ℝ) (m n : ℕ) [NeZero m] [NeZero n]

omit [NeZero m] in
theorem observe_append (F : Eval (Labels n L)) :
    (W.append V).observe M t m F =
      W.observe M t m (condition (V.column n).kernel F) := by
  rw [observe,observe,sample,sample,← (column_append W V n).condition_eq,append_condition]
  apply congrArg (fun G => condition (W.column n).kernel G (M.iid n))
  funext P
  rw [condition_pins]
  have hc : condition (V.column n).kernel (condition (M.channel t) F) =
      condition (M.channel t) (condition (V.column n).kernel F) :=
    funext fun P => condition_comm P _ _ _
  rw [hc]

omit [NeZero m] in
theorem observe_mono {F G : Eval (Labels n L)} (h : F ≤ G) :
    W.observe M t m F ≤ W.observe M t m G :=
  sample_mono _ _ _ _ _ fun P => condition_mono P _ h

theorem mean_mono : Astra.Refines (W.meanLaw M t m n) ((W.append V).meanLaw M t m n) := by
  intro f hf
  rw [W.mean_eval M t m n hf.1,(W.append V).mean_eval M t m n hf.1,observe_append]
  exact W.observe_mono M t m n fun P => empirical_jensen P _ hf

end Side
end Visibility

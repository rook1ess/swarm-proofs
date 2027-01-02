module
public import Visibility.PacketMoment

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

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

def data_exchange (p : ℝ) (z : ℝ) :
    ((baseData M S sm hu).append ((packet H n z p).column n)).Iso
      (baseData M (augmented S H n z p) sm hu) :=
  (Side.Iso.assoc _ _ _).trans ((Side.Iso.refl _).prod (S.column_append _ _))

theorem data_limit (hz : 0 ≤ z) {G : Eval (Labels n L)} (hG : Limited G) :
    Tendsto (fun p => condition (baseData M (augmented S H n z p) sm hu).kernel G Q)
      (𝓝[>] 0) (𝓝 (observed Q (baseData M S sm hu) (site H n) n G z)) := by
  apply (packet_limit H G Q (baseData M S sm hu) hz hG).congr'
  exact Eventually.of_forall fun p => (data_exchange M sm S H hu p z).condition_eq Q G

theorem mean_limit (hz : 0 ≤ z) :
    Tendsto (fun p => fieldMean Q (baseData M (augmented S H n z p) sm hu) (site U n))
      (𝓝[>] 0) (𝓝 (observed Q (baseData M S sm hu) (site H n) n (site U n).info z)) :=
  data_limit M Q sm S H hu hz (G := (site U n).info) (bound_exists _)

def mixedVariance (V : Side X Z) (A : Side X O) (a z : ℝ) :=
  observed P W V a (second A) z - (observed P W V a A.info z)^2

theorem variance_limit (hz : 0 ≤ z) :
    Tendsto (fun p => signalVariance Q (baseData M (augmented S H n z p) sm hu) (site U n))
      (𝓝[>] 0) (𝓝 (mixedVariance Q (baseData M S sm hu) (site H n) (site U n) n z)) := by
  simp_rw [signal_moment]
  exact (data_limit M Q sm S H hu hz (limited_second (site U n))).sub
    ((mean_limit M Q sm S H U hu hz).pow 2)

theorem dependence_limit [DecidableEq L] (hz : 0 ≤ z) :
    Tendsto (fun p => (augmented S H n z p).meanDependence M t n)
      (𝓝[>] 0) (𝓝 (observed (M.iid n) (baseData M S sm hu) (site H n) n Side.burden z)) := by
  apply (data_limit M (M.iid n) sm S H hu hz (G := Side.burden)
    (limited_dependence (labelsAt n) (uniform (Fin n)))).congr'
  filter_upwards with p
  rw [Side.meanDependence,Side.full_append _ M sm hu]
  exact (Side.Iso.comm _ _).condition_eq _ _

end MarkFlow
end Visibility

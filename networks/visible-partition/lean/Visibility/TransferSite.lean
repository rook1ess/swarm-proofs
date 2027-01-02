module
public import Visibility.SiteComparison

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


variable {a A B : ℝ}

theorem receive_comparison (F : Eval (Labels (n+1) L)) (t : ℝ)
    (Q : FiniteLaw (Labels n L)) {x : ℝ}
    (he : ∀ P, x ≤ a+B*F P+A*siteDist P Q) :
    x ≤ a+B*W.receive M t F Q+A*(2/((n:ℝ)+1)+W.displacement M t Q) := by
  have hh := W.receive_mono M t (F := fun _ => x)
    (G := fun P => a+B*F P+A*siteDist P Q) he Q
  rw [← W.receive_distance]
  simpa only [receive,inspectTest,condition,expect_const,expect_add,expect_mul_left] using hh

def motionCost (t b d ρ : ℝ) (n : ℕ) (D : ℝ) :=
  2/((n:ℝ)+1)+√(((Fintype.card L:ℝ)^2*coordScale t b d ρ)*cavityCap M t b ρ n D)

theorem transfer_site (ht : 0 < t) (hd : 0 < d) (sm : Small (oldDensity n t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (ha : 0 ≤ A)
    (F : Eval (Labels n L)) (G : Eval (Labels (n+1) L))
    (he : ∀ Q P, F Q ≤ a + B*G P + A*siteDist P Q) :
    let s := oldDensity n t
    W.fullEval M s F ≤ a+B*W.fullEval M t G+
      A*motionCost M s b d ρ n (W.meanDependence M t (n+1)) := by
  intro s
  have hh := W.full_displacement M ht sm sm.top hd hp hw hρ
  have hv := W.full_sqrt M s (F := W.displacement M s) hh
  have hv' := (W.full_mono M s (F := W.displacement M s) (fun Q => le_abs_self _)).trans hv
  rw [W.full_split M sm (fun a i => (hw a i).2)]
  apply (W.full_mono M s (fun Q => W.receive_comparison M G s Q (he Q))).trans
  rw [full_add,full_add,full_const,full_mul,full_mul,full_add,full_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv') ha)

end Side
end Visibility

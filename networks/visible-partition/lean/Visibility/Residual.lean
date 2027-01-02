module
public import Visibility.Uncentered

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Grow Astra.Binary
variable {L : Type*} [Fintype L] (M : SBM L) {t ε : ℝ}

def residual (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) :=
  Visibility.Star.eval f μ - M.bpValue t μ f

theorem residual_cont (ht : 0 ≤ t) (f : C(Msg L,ℝ)) : Continuous (M.residual t f) :=
  (Visibility.Star.eval_cont f).sub (M.bpValue_fixed ht f)

def witnessTest (ht : 0 ≤ t) (f : C(Msg L,ℝ)) : C(Msg L × Law L,ℝ) :=
  ⟨fun z => (f z.1 - M.bpValue t z.2 f) * M.residual t f z.2,
    ((f.continuous.comp continuous_fst).sub ((M.bpValue_fixed ht f).comp continuous_snd)).mul
      ((M.residual_cont ht f).comp continuous_snd)⟩

variable [DecidableEq L] {n m : ℕ} [NeZero n]

theorem mean_residual_sq (ht : 0 ≤ t) (f : C(Msg L,ℝ)) (s : ℝ) (hm : 0 < m) (i : Fin n) :
    M.graphEval s m (localTest (M.witnessTest ht f) i) =
      M.sampleEval s m n (fun μ => (M.residual t f μ)^2) := by
  let D := M.residual t f
  let P := fun μ => M.bpValue t μ f
  have he (Q : FiniteLaw (Labels n L)) : localTest (M.witnessTest ht f) i Q =
      f (vertex i Q) * D (emp Q) - P (emp Q) * D (emp Q) := sub_mul _ _ _
  have he' (μ : Law L) : (M.residual t f μ)^2 =
      Visibility.Star.eval f μ * D μ - P μ * D μ := by rw [sq,← sub_mul]; rfl
  rw [funext he,funext he',sample_sub,graphEval,Pin.sample_sub]
  have hh := M.exchange s hm i f D (M.residual_cont ht f)
  unfold graphEval at hh
  rw [hh, M.sample_eval (n := n) s m (fun μ => P μ * D μ)]

theorem witness_single (ht : 0 ≤ t) (f : C(Msg L,ℝ)) (s : ℝ) (Q : FiniteLaw (Labels n L)) :
    M.singleTest s (M.witnessTest ht f) Q =
      (M.rootTest s f Q - M.bpValue t (emp Q) f) * M.residual t f (emp Q) := by
  change (M.birth s Q).expect (fun y =>
    (f (M.newRoot s Q y) - M.bpValue t (emp Q) f) * M.residual t f (emp Q)) = _
  rw [expect_mul_right,expect_sub,expect_const]
  rfl

theorem witness_bound (ht : 0 ≤ t) (f : C(Msg L,ℝ)) {B : ℝ} (hB : 0 < B)
    (hb : ∀ μ, |M.residual t f μ| ≤ B) (s : ℝ) (hm : 0 < m)
    (h : ∀ μ, |M.bpValue s μ f - M.bpValue t μ f| ≤ ε)
    (he : M.graphEval (n := n) s m
      (fun Q => |M.rootTest s f Q - M.bpValue s (emp Q) f|) ≤ ε) :
    M.graphEval (n := n) s m (M.singleTest s (M.witnessTest ht f)) ≤ B * (ε+ε) := by
  let E := fun Q : FiniteLaw (Labels n L) => |M.rootTest s f Q - M.bpValue s (emp Q) f|
  have hl (Q : FiniteLaw (Labels n L)) :
      M.singleTest s (M.witnessTest ht f) Q ≤ B*(E Q + ε) := by
    rw [witness_single]
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    exact mul_le_mul (hb _) ((abs_sub_le _ (M.bpValue s (emp Q) f) _).trans
      (add_le_add le_rfl (h _))) (abs_nonneg _) hB.le
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m
    (F := M.singleTest s (M.witnessTest ht f)) (G := fun Q => B*(E Q + ε)) hl).trans
  rw [Pin.sample_mul,Pin.sample_add,Pin.sample_const _ _ _ _ hm]
  exact mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hB.le

end SBM
end Visibility

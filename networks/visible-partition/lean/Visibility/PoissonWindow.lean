module
public import Visibility.PoissonCounts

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

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X)

def second (V : Side X Z) : Eval X := fun Q => V.info Q ^ 2

theorem limited_second : Limited (second V) := by
  obtain ⟨C,_,h⟩ := bound_exists V
  refine ⟨C^2,sq_nonneg _,fun Q => ?_⟩
  rw [second,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h Q) 2

def fieldVariance (a z : ℝ) :=
  observed P W V a (second V) z - (observed P W V a V.info z)^2

def activeVariance (m : ℕ) (p : ℝ) :=
  activated P W V (second V) p m - (activated P W V V.info p m)^2

def activeGap (m k : ℕ) (p : ℝ) :=
  activated P W V V.info p (m+k+k)-activated P W V V.info p m

theorem signal_moment :
    signalVariance P W V = condition W.kernel (second V) P-(fieldMean P W V)^2 := by
  unfold signalVariance probeRisk fieldMean condition second
  simp only [sub_sq,expect_add,expect_sub,expect_mul_left,expect_mul_right,expect_const]
  ring

theorem active_middle (m k : ℕ) :
    signalVariance P (later (later W (gate V hp) m) (gate V hp) k) V =
      activeVariance P W V (m+k) p := by
  rw [signal_moment,fieldMean,activeVariance,← activated_eq P W V hp,← activated_eq P W V hp,
    ← joint_value,← joint_value P W _ V.info]
  rfl

theorem active_endpoints (m k : ℕ) :
    trialGap P (later W (gate V hp) m) V (gate V hp) k = activeGap P W V m k p := by
  rw [trialGap,fieldMean,fieldMean,activeGap,← activated_eq P W V hp,
    ← activated_eq P W V hp,Nat.add_assoc,← joint_value P W _ V.info m (k+k),
    ← joint_value P (later W (gate V hp) m) (gate V hp) V.info k k]
  rfl

theorem add_count {m k : ℝ → ℕ} {c d : ℝ}
    (hm : Tendsto (fun p => (m p:ℝ)*p) (𝓝[>] 0) (𝓝 c))
    (hk : Tendsto (fun p => (k p:ℝ)*p) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun p => ((m p+k p:ℕ):ℝ)*p) (𝓝[>] 0) (𝓝 (c+d)) := by
  simpa only [Nat.cast_add,add_mul] using hm.add hk

theorem center_limit {a t : ℝ} {m : ℝ → ℕ}
    (hm : Tendsto (fun p => (m p:ℝ)*p) (𝓝[>] 0) (𝓝 (a*t))) :
    Tendsto (fun p => activeVariance P W V (m p) p) (𝓝[>] 0) (𝓝 (fieldVariance P W V a t)) :=
  (activated_limit P W V _ (limited_second V) hm).sub
    ((activated_limit P W V _ (bound_exists V) hm).pow 2)

theorem endpoints_limit {a t s : ℝ} {m k : ℝ → ℕ}
    (hm : Tendsto (fun p => (m p:ℝ)*p) (𝓝[>] 0) (𝓝 (a*(t-s))))
    (hk : Tendsto (fun p => (k p:ℝ)*p) (𝓝[>] 0) (𝓝 (a*s))) :
    Tendsto (fun p => activeGap P W V (m p) (k p) p) (𝓝[>] 0)
      (𝓝 (observed P W V a V.info (t+s)-observed P W V a V.info (t-s))) := by
  have hh := add_count (add_count hm hk) hk
  rw [show a*(t-s)+a*s+a*s = a*(t+s) by ring] at hh
  exact (activated_limit P W V _ (bound_exists V) hh).sub
    (activated_limit P W V _ (bound_exists V) hm)

end MarkFlow
end Visibility

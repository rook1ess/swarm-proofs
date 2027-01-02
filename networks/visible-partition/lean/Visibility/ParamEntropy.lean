module
public import Visibility.ParamChange
public import Visibility.ScoreOsc
public import Visibility.EntropyLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Real
variable {Y : Type*} [Fintype Y] {p q r : FiniteLaw Y}

theorem score_lower (hp : ∀ y, 0 < p.weight y) (hq : ∀ y, 0 < q.weight y)
    (hr : ∀ y, 0 < r.weight y) :
    q.expect (fun y => log (p.weight y/r.weight y)) ≤ KL q r := by
  apply sub_nonneg.mp
  convert kl_nonneg hq hp using 1
  unfold KL
  rw [← expect_sub]
  exact expect_congr _ fun y => by
    rw [log_div (hq y).ne' (hr y).ne',log_div (hp y).ne' (hr y).ne',
      log_div (hq y).ne' (hp y).ne']
    ring

end Pin

namespace SBM
open Astra.Binary Real Pin GraphKL
variable {L : Type*} [Fintype L] (M N : SBM L) {n : ℕ} {t d b δ : ℝ}

def entropyFactor (L : Type*) [Fintype L] (d b t : ℝ) :=
  changeFactor L b t (2 * GraphKL.width d b)

theorem entropy_change (hd : 0 < d) (hd' : d ≤ 1)
    (hm : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hu : ∀ i j, N.kernel i j ≤ b)
    (hδ : 0 ≤ δ) (hc : M.Close N δ)
    (hn : 0 < (n:ℝ)) (sm : Small (t/n) b) :
    M.entropy n t - N.entropy n t ≤ entropyFactor L d b t * δ := by
  let W := M.network sm (fun i j => (hm i j).2)
  let F := W.score (M.iid n)
  have hw := width_pos hd sm.hpos
  have hD : 0 ≤ 2 * GraphKL.width d b := by positivity
  have hf : Changes (fun z : Sample n L => F z.2) (2*GraphKL.width d b) := by
    constructor
    · intro _ g e a c
      exact W.score_stable _ (fun x => M.net_osc hd hd' sm hm x g e a c)
    · intro _ _ _ _ _; simpa using hD
  have he := (abs_le.mp (M.joint_change N hn sm (fun i j => (hm i j).2) hu hδ hc hD hf)).2
  rw [M.marginal,N.marginal] at he
  have hq : ∀ g, 0 < (N.law n t).weight g := fun g => expect_pos _ fun x => N.graph_positive sm hu x g
  have hp := W.output_pos (M.iid n)
  have hr := W.full
  have hle : (N.law n t).expect F ≤ KL (N.law n t) W.base := score_lower hp hq hr
  rw [Model.entropy_formula _ _ _ hr,Model.entropy_formula _ _ _ hr,← sub_div,
    div_le_iff₀ hn,mul_comm]
  change (M.law n t).expect F - KL (N.law n t) W.base ≤ _
  exact (sub_le_sub_left hle _).trans he

theorem F_change (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) (hb : 1 ≤ b)
    (hm : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hu : ∀ i j, N.kernel i j ≤ b)
    (hδ : 0 ≤ δ) (hc : M.Close N δ) :
    M.F t - N.F t ≤ entropyFactor L d b t * δ := by
  apply le_of_tendsto ((M.entropy_limit ht).sub (N.entropy_limit ht))
  filter_upwards [small_eventually ht hb] with n hn
  exact M.entropy_change N hd hd' hm hu hδ hc hn.1 hn.2

theorem F_lipschitz (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) (hb : 1 ≤ b)
    (hm : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hu : ∀ i j, N.kernel i j ∈ Set.Icc d b)
    (hδ : 0 ≤ δ) (hc : M.Close N δ) :
    |M.F t - N.F t| ≤ entropyFactor L d b t * δ :=
  abs_sub_le_iff.mpr ⟨M.F_change N ht hd hd' hb hm (fun i j => (hu i j).2) hδ hc,
    N.F_change M ht hd hd' hb hu (fun i j => (hm i j).2) hδ (hc.symm _ _)⟩

end SBM
end Visibility

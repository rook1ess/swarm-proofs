module
public import Visibility.PriceConcentration
public import Visibility.SmallKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary GraphKL
def logRatio {X : Type*} [Fintype X] (P Q : FiniteLaw X) (g : X) := log (P.weight g / Q.weight g)

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] (M : SBM L) (N : SBM C)
    {n : ℕ} {t b d : ℝ}

theorem ratio_osc (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) :
    Osc (logRatio (M.law n t) (N.law n t)) (fun _ => 4*width d b) := by
  let W := M.network sm (fun a i => (hm a i).2)
  let V := N.network sm (fun a i => (hn a i).2)
  have he (g) : logRatio (M.law n t) (N.law n t) g =
      W.score (M.iid n) g - V.score (N.iid n) g := by
    have hp := (W.output_pos (M.iid n) g).ne'
    have hq := (V.output_pos (N.iid n) g).ne'
    have hr := (W.full g).ne'
    change log (((M.iid n).output W.kernel).weight g / ((N.iid n).output V.kernel).weight g) =
      log (((M.iid n).output W.kernel).weight g / W.base.weight g) -
      log (((N.iid n).output V.kernel).weight g / W.base.weight g)
    rw [log_div hp hq,log_div hp hr,log_div hq hr]
    ring
  intro g i a j
  rw [he,he,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have h₁ := W.score_stable (M.iid n) (fun x => M.net_osc hd hd' sm hm x g i a j)
  have h₂ := V.score_stable (N.iid n) (fun x => N.net_osc hd hd' sm hn x g i a j)
  linarith

theorem ratio_variance (ht : 0 < t) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ n : ℕ in atTop,
      (M.law n t).expect (fun g => (logRatio (M.law n t) (N.law n t) g -
        Pin.KL (M.law n t) (N.law n t))^2) ≤ n*V := by
  obtain ⟨d₁,b₁,h₁,g₁,w₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,h₂,_,w₂⟩ := N.two_sided_bound
  let b := max b₁ b₂
  let d := min (min d₁ d₂) 1
  have hd : 0 < d := lt_min (lt_min h₁ h₂) zero_lt_one
  have hb : 1 ≤ b := g₁.trans (le_max_left ..)
  have hw (a j) : M.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_left ..).trans ((min_le_left ..).trans (w₁ a j).1),(w₁ a j).2.trans (le_max_left ..)⟩
  have hu (a j) : N.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_left ..).trans ((min_le_right ..).trans (w₂ a j).1),(w₂ a j).2.trans (le_max_right ..)⟩
  let c := 4*width d b
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 < c := mul_pos (by norm_num) (width_pos hd hb')
  refine ⟨t*b*c^2+(t*b*c+c)^2,by positivity,?_⟩
  filter_upwards [small_eventually ht hb] with n hn
  let F := logRatio (M.law n t) (N.law n t)
  have hF : Changes (fun z : Sample n L => F z.2) c :=
    ⟨fun _ => M.ratio_osc N hd (min_le_right ..) hn.2 hw hu,fun _ _ _ _ _ =>
      by simp only [sub_self,abs_zero];exact hc.le⟩
  have hv := M.joint_variance hn.1 hn.2 (fun a i => (hw a i).2) hc.le hF
  change (M.law n t).expect (fun g => (F g - (M.law n t).expect F)^2) ≤ _
  rw [covariance_centered,Model.joint,expect_bind,expect_bind] at hv
  rw [Model.law,output_expect,output_expect]
  simpa only [sq] using hv

end SBM
end Visibility

module
public import Visibility.TemplateFit
public import Visibility.FreshScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Net RecoveryFit
namespace Net

theorem unit_le (D : ℕ) : Net.unit D ≤ 1 := by
  unfold Net.unit
  exact (div_le_one (by positivity)).mpr (by simp)

end Net

namespace SBM
variable {q m H : ℕ} [NeZero m] (M : SBM (Fin q)) (E : Experiment)
    (π : Grouping (Fin q) (Fin E.claim)) {b : ℝ}

def planted (z : Sample (E.front m) (Fin q)) : Template E.claim :=
  ⟨q,M,π,fun D => M.posn D E.u (E.anchor m z.2) z.1⟩

theorem planted_gap (hu : ∀ a i, M.kernel a i ≤ b) (hH : 1/(H:ℝ) ≤ E.amplitude b)
    {z : Sample (E.front m) (Fin q)}
    (h : M.Separated π E.spacing (E.anchor m z.2) z.1) (D : ℕ) :
    Across ((M.planted E π z).position D) π.val (Net.unit D/H) := by
  let u := E.anchor m z.2
  have hp := Net.unit_pos D
  have hv := mul_pos hp E.u_pos
  have he (a) : Net.unit D * E.u * M.intensity u z.1 a ≤ E.u*b := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg E.u_pos.le (M.intensity_nonneg _ _ _))
      (Net.unit_le D)).trans (mul_le_mul_of_nonneg_left (M.intensity_le hu _ _ _) E.u_pos.le)
  intro a i hai
  apply le_trans _ (Net.exp_separation (he a) (he i))
  rw [← mul_sub,abs_mul,abs_of_pos hv]
  calc
    _ = Net.unit D * (1/(H:ℝ)) := by ring
    _ ≤ Net.unit D * E.amplitude b := mul_le_mul_of_nonneg_left hH hp.le
    _ = Real.exp (-(E.u*b)) * (Net.unit D*E.u*E.spacing) := by unfold Experiment.amplitude; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h (a,i) hai) hv.le)
      (Real.exp_pos _).le

theorem planted_within {z : Sample (E.front m) (Fin q)}
    (h : M.markSpread π (E.anchor m z.2) z.1 ≤ radius H / 2) :
    Within ((M.planted E π z).position H) π (radius H) := by
  intro a i hai
  apply (M.posn_lip H E.u_pos (E.anchor m z.2) z.1 a i).trans
  have he : Net.unit H*E.u ≤ 1 :=
    (mul_le_of_le_one_left E.u_pos.le (Net.unit_le _)).trans E.u_lt.le
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
    ((M.spread_pair π a i hai).trans (by linarith))

structure Adequate (b : ℝ) (H : ℕ) : Prop where
  positive : 0 < H
  size : q ≤ H
  floor : ∀ a, 1/(H:ℝ) ≤ M.prior.weight a
  ceiling : ∀ a i, M.kernel a i ≤ H
  separation : 1/(H:ℝ) ≤ E.amplitude b

theorem adequate_large (b : ℝ) : ∀ᶠ H : ℕ in atTop, M.Adequate E b H := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := hh.const_div_atTop 1
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop q,
    eventually_all.mpr (fun a => he.eventually_lt_const (M.full a)),
    eventually_all.mpr (fun a => eventually_all.mpr fun i =>
      hh.eventually (eventually_ge_atTop (M.kernel a i))),
    he.eventually_lt_const (E.amplitude_pos b)] with H hp hq hf hc hs
  exact ⟨hp,hq,fun a => (hf a).le,hc,hs.le⟩

theorem planted_good (hu : ∀ a i, M.kernel a i ≤ b) (ha : M.Adequate E b H)
    {z : Sample (E.front m) (Fin q)} (h : M.Separated π E.spacing (E.anchor m z.2) z.1)
    {A : Tables} (hf : loss (M.planted E π z).tables A m ≤ H/Real.sqrt m) :
    (M.planted E π z).Good A m H :=
  ⟨ha.positive,ha.size,ha.floor,ha.ceiling,
    fun D => M.posn_unit D E.u_pos _ _,M.planted_gap E π hu ha.separation h,hf⟩

end SBM
end Visibility

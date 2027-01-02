module
public import Visibility.DirectionGap
public import Visibility.ModelSpace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {v : ℝ}

def Strong (M : Mother A) := ∀ i, 8 ≤ M.w i

def attenuate (h : M.Strong) (R : Hidden A) (hv : v ∈ Set.Icc (0:ℝ) 1) : Hidden A where
  r := R.r
  valid := R.valid
  a := (1-v) * M.amplitude R
  range := by
    have hp := M.amplitude_pos R
    exact ⟨mul_nonneg (sub_nonneg.mpr hv.2) hp.le,
      (mul_le_of_le_one_left hp.le (sub_le_self _ hv.1)).trans_lt
        ((M.amplitude_small R h).trans_lt (by norm_num))⟩

def original (h : M.Strong) (R : Hidden A) : Hidden A :=
  attenuate h R (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) 1)

theorem original_a (h : M.Strong) (R : Hidden A) : (original h R).a = M.amplitude R := by
  simp [original,attenuate]

theorem attenuate_small (h : M.Strong) (R : Hidden A) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (attenuate h R hv).a ≤ 1/4 :=
  (mul_le_of_le_one_left (M.amplitude_pos R).le (sub_le_self _ hv.1)).trans
    (M.amplitude_small R h)

variable {T : Type*} [TopologicalSpace T] {F : T → Hidden A}

theorem gram_cont (M : Mother A) (hr : ∀ i, Continuous fun t => (F t).r i) :
    Continuous (fun t => M.gram (F t) (F t)) := by
  have hf (k) : Continuous (fun t => M.effective (F t) k) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hr i)
  have hg : Continuous (fun t => ∑' k, M.pairMass k *
      (M.effective (F t) k * M.effective (F t) k)) := by
    apply continuous_tsum (fun k => continuous_const.mul ((hf k).mul (hf k))) M.pair_series.summable
    intro k t
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (M.pair_nonneg k) (mul_self_nonneg _))]
    exact mul_le_of_le_one_right (M.pair_nonneg _) (M.direction_interval _ _ _).2
  exact hg.congr fun t => (M.gram_series (F t) (F t)).tsum_eq

theorem amplitude_cont (M : Mother A) (hr : ∀ i, Continuous fun t => (F t).r i) :
    Continuous (fun t => M.amplitude (F t)) :=
  continuous_const.div (M.gram_cont hr).sqrt (fun _ => (sqrt_pos.mpr (M.gram_pos _ _)).ne')

theorem original_cont (h : M.Strong) (hr : ∀ i, Continuous fun t => (F t).r i) :
    Continuous (fun t => M.child (original h (F t))) := by
  apply SBM.model_cont
  · intro i
    change Continuous (fun t => M.prior.weight i.1 * (ternary ((F t).r i.1)).weight i.2)
    simp only [ternary,clip]
    split <;> fun_prop (disch := exact hr _)
  intro i j
  change Continuous (fun t => M.w i.1 * M.w j.1 *
    (1-(original h (F t)).a*Quadrature.sign i.2*Quadrature.sign j.2))
  simp only [original_a]
  exact continuous_const.mul (continuous_const.sub
    (((M.amplitude_cont hr).mul continuous_const).mul continuous_const))

end Mother
end Visibility

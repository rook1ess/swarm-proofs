module
public import Visibility.ProbeContrast

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {S : Finset (L → ℝ)} {ε c : ℝ}

omit [Nonempty L] in
theorem channel_probes (hd : 0 < d) (hd' : d < 1) (hb : 1 < b) (hr : 1 ≤ r)
    (hS : ∀ g ∈ S, Box d b g) (he : 0 < ε) :
    ∃ (R : S → Side L Bool) (K : ℝ), 0 < K ∧
      ∀ i : S, ∀ D : Dual L, (D (entropyTest hd i.val))^2 ≤
        2*ε^2*radius D hd b r ^ 2 + K*(D (costTest (R i)))^2 := by
  obtain ⟨s,hs,hl,hu,hc⟩ := small_parameter (L := L) hd' hb r he
  have h (i : S) : Admissible d b s i.val :=
    ⟨hd,hs,hS i.val i.property,near_box hl hu (offset_small (hS _ i.property) hd hs.le)⟩
  refine ⟨fun i => binarySide (h i),2*((1+s)/s)^2,by positivity,?_⟩
  intro i D
  have hh := replace_cost hd (hd'.trans hb).le hr D (h i) hl hu hc
  rw [← sq_abs (D (entropyTest hd i.val))]
  apply (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
  have hh' (x y : ℝ) : (ε*x+(1+s)/s*|y|)^2 ≤ 2*ε^2*x^2+2*((1+s)/s)^2*y^2 := by
    rw [← sq_abs y]
    linarith only [sq_nonneg (ε*x-(1+s)/s*|y|)]
  exact hh' _ _

omit [Nonempty L] in
theorem single_readout (hd : 0 < d) (hg : Box d b g) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b)
    (h : ∀ D : Dual L, (D (entropyTest hd g))^2 ≤
        2*ε^2*radius D hd b r ^ 2 + c*(D (costTest H))^2) :
    W.fullEval M (n := n) t
      (fun Q => (readout (emp Q) g - readout (averageLaw M W t n) g)^2) ≤
      2*ε^2*graphDispersion M W t n hd b r + c*markVariance M W H sm hu := by
  rw [graphDispersion,← mark_variance_eq,← W.full_mul,← W.full_mul,← W.full_add]
  apply W.full_mono
  intro Q
  have he := h (gap (emp Q) (averageLaw M W t n))
  rw [gap,sub_apply,readout_apply hd hg,readout_apply hd hg] at he
  exact he

def probeSum {I : Type*} [Fintype I] (R : I → Side L Bool)
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  ∑ i, (markVariance M W (boost (R i)) sm hu +
    markVariance M W (boost (Side.empty L)) sm hu)

theorem probe_sum_bound (hd : 0 < d) (hS : ∀ g ∈ S, Box d b g)
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (R : S → Side L Bool)
    (hc : 0 ≤ c) (h : ∀ i : S, ∀ D : Dual L, (D (entropyTest hd i.val))^2 ≤
        2*ε^2*radius D hd b r ^ 2 + c*(D (costTest (R i)))^2) :
    graphVariance M W t n S ≤
      S.card*(2*ε^2)*graphDispersion M W t n hd b r + c*32*probeSum M W R sm hu := by
  rw [graphVariance,← Finset.sum_coe_sort]
  apply (Finset.sum_le_sum fun i _ => single_readout M W (R i) hd (hS i.val i.property)
    sm hu (h i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ← mul_assoc]
  apply add_le_add le_rfl
  unfold probeSum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (mark_variance_bound M W (R i) sm hu) hc).trans_eq
      (mul_assoc _ _ _).symm

end ReplicaMetric
end Visibility

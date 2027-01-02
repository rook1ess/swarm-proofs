module
public import Visibility.IsolatedGain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}

variable {J : Type*} [Fintype J] (H : Side L J) {s U : ℝ}


variable {x : ℝ}

def quality (L : Type*) [Fintype L] (C T ρ : ℝ) :=
  exp (-T)*ρ*(4⁻¹/(2*Fintype.card L*C))

theorem isolated_noise (hp : 0 < ρ) (hc : 0 < C)
    (hw : MomentBound W C) (hh : reveals H) (hf : Supported f)
    (ht : 0 ≤ t) (ht' : t ≤ T) (hm : M.HasPrior μ) (v : Children L 0)
    (hv : ρ ≤ M.mass t v) (hi : deep (ρ/exp T) (M.root t v))
    (hx : 0 ≤ x) (h : ∀ u, deep (ρ/exp T/cutoff L C) u → x ≤ gain noisy u f) :
    quality L C T ρ*x ≤ gap (H.fuse (W.update M ht hm)) (W.update M ht hm) f := by
  have hq := positive_gain W H (by positivity : 0 < ρ/exp T) hi hc hw hh hf hx h
  apply le_trans _ (gain_isolated M W H ht hm v hf)
  rw [quality,mul_assoc]
  apply mul_le_mul (mul_le_mul (exp_le_exp.mpr (neg_le_neg ht')) hv hp.le
    (exp_pos _).le) _ (by positivity) (mul_nonneg (exp_pos _).le (M.mass_pos _ _).le)
  rwa [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]

omit [Nonempty L] [DecidableEq L] in
theorem pulse_monotone (ht : 0 ≤ t) (hs : 0 ≤ s) (hs' : s ≤ U) (hz : U ≤ x)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Astra.Refines μ ν)
    (hf : Supported f) :
    (U-s)*exp (-x)*gap (H.fuse (W.update M ht hn)) (W.update M ht hn) f ≤
      gap (clockBP M W H ht hn U) (clockBP M W H ht hm s) f := by
  have he := pulse_gain W H (M.updateLaw ht hn) f hf hs hs'
  have ha := pulse_order W H hs (M.bp_mono ht hm hn ho) f hf
  have hu := gap_positive (H.fuse_ge (W.update M ht hn)) f hf
  apply le_trans _ (he.trans (sub_le_sub le_rfl ha))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg hz)) (sub_nonneg.mpr hs')) hu

end Ordered
end Visibility

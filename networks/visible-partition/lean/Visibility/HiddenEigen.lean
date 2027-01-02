module
public import Visibility.ModeExpansion
public import Visibility.SegmentPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Modes
variable {L U : Type*} [Fintype L] [Fintype U] [DecidableEq U]
  (M : SBM L) (π : Grouping L U) {t s r d B : ℝ}

def residual := M.difference (M.flatten π)

theorem symmetric (a b : L) : residual M π a b = residual M π b a := by
  unfold residual SBM.difference
  rw [M.symmetric a b,(M.flatten π).symmetric a b]

theorem annihilate (he : M.Equitable π) (a : L) (c : U) :
    ∑ b, M.part π c b * residual M π b a = 0 := by
  have h (b) : M.part π c b * residual M π b a =
      M.part π c b * M.kernel a b -
      M.part π c b * (M.quotient π).kernel (π.val a) c := by
    rw [symmetric]
    by_cases hb : π.val b = c
    · simp only [residual,SBM.difference,SBM.flatten,hb,mul_sub]
    simp [SBM.part,hb]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  change M.row π a c - (M.coarsePrior π).weight c * _ = _
  rw [M.quotient_row π he,mul_div_cancel₀ _ (M.coarse_pos π c).ne',sub_self]

variable [DecidableEq L] {e : L → ℝ} {v : L → L → ℝ}

theorem invisible_mode (he : M.Equitable π) (hx : Expansion M.prior (residual M π) e v)
    (i : L) (hi : e i ≠ 0) (c : U) : M.classMean π c (v i) = 0 := by
  apply mul_left_cancel₀ hi
  rw [mul_zero,SBM.classMean,Finset.mul_sum]
  have h (a) : e i * (M.part π c a * v i a) =
      ∑ b, M.prior.weight b * v i b * (M.part π c a * residual M π a b) := by
    rw [mul_left_comm,← hx.eigen,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,annihilate M π he,mul_zero,Finset.sum_const_zero]

theorem eigen_mode (he : M.Equitable π) (hx : Expansion M.prior (residual M π) e v)
    (i : L) (hi : e i ≠ 0) : M.Eigen (v i) (e i) := by
  intro b
  rw [← hx.eigen]
  have hh := M.sum_classes π (v i) ((M.quotient π).kernel (π.val b))
  simp only [invisible_mode M π he hx i hi,zero_mul,Finset.sum_const_zero] at hh
  simp only [residual,SBM.difference,SBM.flatten,mul_sub,Finset.sum_sub_distrib,hh,sub_zero]
  exact Finset.sum_congr rfl fun a _ => by rw [M.symmetric a b]

def selected (e : L → ℝ) (v : L → L → ℝ) (i : L) : L → ℝ :=
  if e i = 0 then 0 else v i

theorem selected_zero (he : M.Equitable π) (hx : Expansion M.prior (residual M π) e v)
    (i : L) (c : U) : M.classMean π c (selected e v i) = 0 := by
  rw [selected]
  split
  · simp [SBM.classMean]
  · rename_i hh; exact invisible_mode M π he hx i hh c

theorem mode_centered (he : M.Equitable π) (hx : Expansion M.prior (residual M π) e v)
    (i : L) : M.prior.expect (selected e v i) = 0 := by
  have h := M.sum_classes π (selected e v i) (fun _ => 1)
  simpa only [expect,selected_zero M π he hx,mul_one,Finset.sum_const_zero] using h

end Modes
end Visibility

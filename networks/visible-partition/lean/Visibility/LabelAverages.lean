module
public import Visibility.DegreeTheorem

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {L C : Type*} [Fintype L] [DecidableEq L] {n : ℕ}

def unitScore : Algorithm := fun _ _ _ => ⟨1,by simp⟩

namespace SBM
variable (M : SBM L)

def tag (a c : L) := if c = a then 1 / M.prior.weight a else 0

def contrast (a b c : L) := M.tag a c - M.tag b c

theorem tag_nonneg (a c : L) : 0 ≤ M.tag a c := by
  unfold tag
  split
  · exact div_nonneg zero_le_one (M.prior.nonneg _)
  · exact le_rfl

theorem tag_mean (a : L) (w : L → ℝ) :
    M.prior.expect (fun c => w c * M.tag a c) = w a := by
  simp only [expect,tag,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  have := M.full a
  field_simp

theorem tag_one (a : L) : M.prior.expect (M.tag a) = 1 := by
  simpa using M.tag_mean a (fun _ => 1)

theorem contrast_zero (a b : L) : M.prior.expect (M.contrast a b) = 0 := by
  unfold contrast
  rw [expect_sub,tag_one,tag_one,sub_self]

theorem contrast_signal [Fintype C] [DecidableEq C] (π : Grouping L C) (a b : L) :
    M.Signal π (M.contrast a b) ↔ π.val a ≠ π.val b := by
  have he (d : C) (i : L) : M.classMean π d (M.tag i) = if π.val i = d then 1 else 0 := by
    have hh := M.full i
    simp only [classMean,tag,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [part]
    split <;> field_simp
    simp
  have h (c : C) : M.classMean π c (M.contrast a b) =
      (if π.val a = c then (1:ℝ) else 0) - (if π.val b = c then (1:ℝ) else 0) := by
    rw [← he,← he]
    simp only [classMean,contrast,mul_sub,Finset.sum_sub_distrib]
  constructor
  · rintro ⟨c,hc⟩ hab
    exact hc (by rw [h,hab,sub_self])
  · intro hab
    exact ⟨π.val a,by simp [h,Ne.symm hab]⟩

/-- True-label empirical mean of the scores. The denominator is the number
of occurrences of the label. Lean assigns zero when the label is absent. -/
def labelAvg (a : L) (x : Score n) (z : Sample n L) :=
  (∑ i, (x z.2 i).val * (if z.1 i = a then (1:ℝ) else 0)) /
    ∑ i, if z.1 i = a then (1:ℝ) else 0

def labelGap (a b : L) (x : Score n) (z : Sample n L) := |labelAvg a x z - labelAvg b x z|

theorem label_est (a : L) (x : Score n) (z : Sample n L) :
    |labelAvg a x z - signedSum (M.tag a) x z / n| ≤
    correlation (fun c => M.tag a c - 1) (unitScore n) z := by
  let S := ∑ i, (x z.2 i).val * (if z.1 i = a then (1:ℝ) else 0)
  let N := ∑ i, if z.1 i = a then (1:ℝ) else 0
  have hb : |S| ≤ N := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split <;> simp [score_le]
  have hS : signedSum (M.tag a) x z = S / M.prior.weight a := by
    rw [signedSum]
    unfold S
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold tag
    split <;> simp [div_eq_mul_inv]
  have hN : signedSum (fun c => M.tag a c - 1) (unitScore n) z =
      N / M.prior.weight a - n := by
    simp only [signedSum,unitScore,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    unfold N
    rw [Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by unfold tag; split <;> simp
  rw [correlation,hS,hN]
  change |S/N - S/_/_| ≤ _
  by_cases hn : n = 0
  · subst n
    simp [S,N]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hw := M.full a
  by_cases h : N = 0
  · have hs : S = 0 := abs_nonpos_iff.mp (hb.trans_eq h)
    rw [hs,zero_div,zero_div,zero_div,sub_zero,abs_zero]
    exact abs_nonneg _
  have h' : 0 < N := lt_of_le_of_ne ((abs_nonneg _).trans hb) (Ne.symm h)
  have ha : |S/N| ≤ 1 := by rw [abs_div,abs_of_pos h',div_le_one h']; exact hb
  have he : S/N - S/M.prior.weight a/n = -(S/N) * ((N/M.prior.weight a - n)/n) := by
    field_simp
    ring
  rw [he,abs_mul,abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem gap_est (a b : L) (x : Score n) (z : Sample n L) :
    |labelGap a b x z - correlation (M.contrast a b) x z| ≤
    correlation (fun c => M.tag a c - 1) (unitScore n) z +
    correlation (fun c => M.tag b c - 1) (unitScore n) z := by
  have he : signedSum (M.contrast a b) x z =
      signedSum (M.tag a) x z - signedSum (M.tag b) x z := by
    simp only [signedSum,contrast,mul_sub,Finset.sum_sub_distrib]
  rw [labelGap,correlation,he,sub_div]
  have rev (u v : ℝ) : abs (|u| - |v|) ≤ |u-v| := by
    refine abs_sub_le_iff.mpr ⟨abs_sub_abs_le_abs_sub _ _,?_⟩
    rw [abs_sub_comm u v]
    exact abs_sub_abs_le_abs_sub _ _
  apply (rev _ _).trans
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (M.label_est a x z) (M.label_est b x z))

theorem freq_lln (t : ℝ) (a : L) :
    Tendsto (fun n => M.gain t (fun c => M.tag a c - 1) (unitScore n)) atTop (𝓝 0) := by
  have h := M.zero_invisible (f := fun c => M.tag a c - 1)
    (by rw [expect_sub,expect_const,tag_one,sub_self]) unitScore
  simpa only [gain,correlation,signedSum,unitScore,one_mul,Model.joint,expect_bind,expect_const]
    using h

theorem gap_lln (t : ℝ) (a b : L) (x : Algorithm) :
    Tendsto (fun n => (M.joint n t).expect (fun z =>
      |labelGap a b (x n) z - correlation (M.contrast a b) (x n) z|)) atTop (𝓝 0) := by
  have h := (M.freq_lln t a).add (M.freq_lln t b)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => expect_nonneg _ fun _ => abs_nonneg _) fun n => ?_
  simpa only [expect_add,gain] using expect_mono (M.joint n t) (M.gap_est a b (x n))

end SBM
end Visibility

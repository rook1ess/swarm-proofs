module
public import Visibility.RateEstimates

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The smoothing theorem applied to the path of laws at a contact. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u

/-- A continuous nonnegative function that is somewhere positive has a positive average. -/
theorem soft_pos {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ y, 0 ≤ f y) (hi : Integrable f soft)
    {y₀ : ℝ} (h : 0 < f y₀) : 0 < ∫ y, f y ∂soft := by
  rw [soft_eval]
  have hg : Continuous fun y => f y*dens y := hc.mul dens_cont
  have hi' := (soft_iff f).mp hi
  rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (hn y) (dens_pos y).le) hi']
  exact hg.isOpen_support.measure_pos volume ⟨y₀,(mul_pos h (dens_pos y₀)).ne'⟩

def cut (a y : ℝ) := min (exp y) a

theorem cut_cont (a : ℝ) : Continuous (cut a) := continuous_exp.min continuous_const

theorem cut_range {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : |cut a y| ≤ a := by
  unfold cut
  rw [abs_of_nonneg (le_min (exp_pos y).le ha)]
  exact min_le_right _ _

def cutSpread := secondSpread soft (cut 1)

theorem cutSpread_pos : 0 < cutSpread := by
  let m := ∫ y, cut 1 y ∂soft
  have hc : Continuous fun y => (cut 1 y-m)^2 := ((cut_cont 1).sub continuous_const).pow 2
  have hi : Integrable (fun y => (cut 1 y-m)^2) soft :=
    Spread.bounded_int hc (A := (1+|m|)^2) fun y => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (cut_range zero_le_one y) le_rfl)) 2
  have h : ∃ y₀, cut 1 y₀ ≠ m := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h (-1)
    unfold cut at h₀ h₁
    rw [exp_zero,min_self] at h₀
    have h₂ : exp (-1) < 1 := by rw [exp_lt_one_iff];norm_num
    rw [min_eq_left h₂.le] at h₁
    linarith
  obtain ⟨y₀,hy⟩ := h
  exact soft_pos hc (fun _ => sq_nonneg _) hi (y₀ := y₀) (by
    have := sub_ne_zero.mpr hy
    positivity)

/-- Truncation at a higher level does not decrease the spread. -/
theorem cut_spread {a : ℝ} (ha : 1 ≤ a) : cutSpread ≤ secondSpread soft (cut a) := by
  have ha₀ : 0 ≤ a := by linarith
  let m := ∫ y, cut a y ∂soft
  let m₁ := ∫ y, cut 1 y ∂soft
  let e := min m 1
  have h₁ : Integrable (cut 1) soft := Spread.bounded_int (cut_cont 1) (cut_range zero_le_one)
  have hs {c x : ℝ} (hc : 0 ≤ c) : Integrable (fun y => (cut c y-x)^2) soft :=
    Spread.bounded_int (((cut_cont c).sub continuous_const).pow 2) (A := (c+|x|)^2) fun y => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (cut_range hc y) le_rfl)) 2
  have h₂ : (∫ y, (cut 1 y-m₁)^2 ∂soft) ≤ ∫ y, (cut 1 y-e)^2 ∂soft := by
    have he (y : ℝ) : (cut 1 y-m₁)^2 = (cut 1 y-e)^2+((-2*(m₁-e))*cut 1 y+(m₁^2-e^2)) := by ring
    simp_rw [he]
    have hA : Integrable (fun y => (-2*(m₁-e))*cut 1 y+(m₁^2-e^2)) soft :=
      (h₁.const_mul _).add (integrable_const _)
    have hB : ∫ y, ((-2*(m₁-e))*cut 1 y+(m₁^2-e^2)) ∂soft = -2*(m₁-e)*m₁+(m₁^2-e^2) := by
      rw [integral_add (h₁.const_mul _) (integrable_const _),integral_const_mul,integral_const,
        probReal_univ,one_smul]
    rw [integral_add (hs zero_le_one) hA,hB]
    linarith only [sq_nonneg (m₁-e),show -2*(m₁-e)*m₁+(m₁^2-e^2) = -(m₁-e)^2 by ring]
  apply h₂.trans
  apply integral_mono (hs zero_le_one) (hs ha₀)
  intro y
  change (cut 1 y-e)^2 ≤ (cut a y-m)^2
  have hc : cut 1 y = min (cut a y) 1 := by
    unfold cut
    rw [min_assoc,min_eq_right ha]
  rw [hc,← sq_abs,← sq_abs (cut a y-m)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  have hh := abs_min_sub_min_le_max (cut a y) 1 m 1
  rwa [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at hh

theorem cut_square {a : ℝ} (ha : 0 ≤ a) : ∫ y, cut a y ^ 2 ∂soft ≤ moment 2 := by
  have h₁ : Integrable (fun y => cut a y ^ 2) soft :=
    Spread.bounded_int ((cut_cont a).pow 2) (A := a^2) fun y => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (cut_range ha y) 2
  apply integral_mono h₁ (exp_soft (k := 2) (by norm_num))
  intro y
  change min (exp y) a ^ 2 ≤ exp (2*y)
  have he : exp (2*y) = exp y ^ 2 := by rw [← exp_nat_mul];norm_num
  rw [he]
  exact pow_le_pow_left₀ (le_min (exp_pos y).le ha) (min_le_left _ _) 2

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type u} [Fintype I]

namespace Contact
variable {M : SBM L} {R : I → Side L Bool} {d b D T c₁ r : ℝ}

theorem smooth (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : tailRate d b r < 1) (hR : Rich M)
    (hD : 0 < D) :
    ∃ Ks : ℝ, 0 < Ks ∧ ∀ h₁ H₁ C₃ : ℝ, h₁ ≤ 1 →
      ∀ c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁,
        c.h^2+c.spreadSize hd hw r+c.offError hd hw r ^ 2 ≤ Ks*c.total hd hw r := by
  obtain ⟨K,hK,h⟩ := smoothing.{0,0} M (simultaneous R) hd hb hr hw hR hp
    (simultaneous_reveals R) T 1 hD cutSpread_pos (D := moment 2) (moment_pos 2 (by norm_num)).le
  refine ⟨K,hK,?_⟩
  intro h₁ H₁ C₃ h₁' c
  have hh := c.strength
  have hh1 : c.h ≤ 1 := c.width.trans h₁'
  have ha : 1 ≤ 1/c.h := by rw [le_div_iff₀ hh];linarith
  have ha₀ : 0 ≤ 1/c.h := by linarith
  have hl : level 0 c.h (cut (1/c.h)) = c.field := by
    funext y
    change 0+c.h*min (exp y) (1/c.h) = min (c.h*exp y) 1
    rw [zero_add,mul_min_of_nonneg _ _ hh.le,mul_one_div_cancel hh.ne']
  have hm : Monotone (cut (1/c.h)) := fun _ _ hh => min_le_min_right _ (exp_le_exp.mpr hh)
  have hs := h c.W c.mom c.t c.time.le c.top soft c.path (cut (1/c.h)) (c.path_rising hw) hm
    ⟨_,cut_range ha₀⟩ (cut_square ha₀) (cut_spread ha) 0 c.h hh.le ⟨le_rfl,zero_le_one⟩
    (fun y => by rw [hl];exact c.field_range y)
  have h₂ := hs.2
  unfold smoothLoss combinedLoss at h₂
  rw [hl] at h₂
  have hi : Ordered.defect M c.W (simultaneous R) c.time.le hd b r
      (posteriorMean M (rising_weak M soft (c.path_rising hw))) 0 = c.offError hd hw r := by
    unfold Ordered.defect offError
    rw [clock_bp_initial,← error_gap]
    rfl
  rw [hi] at h₂
  have h₃ : 0 ≤ secondSpread soft c.field := Ordered.spread_nonneg _ _
  have h₄ := Ordered.spread_nonneg soft (fun y => (simultaneous R).average (c.path y).val)
  have h₅ := sq_nonneg (Ordered.defect M c.W (simultaneous R) c.time.le hd b r
    (posteriorMean M (rising_weak M soft (c.path_rising hw))) (∫ i, c.field i ∂soft))
  have h₆ := (c.total_parts hd hw hb.le hr.le).2.2.1
  change Ordered.dispersion _ hd b r+_+_+_+_+_ ≤ K*(c.bulge hw+∫ y, c.resid hd r y ∂soft) at h₂
  have h₇ := mul_le_mul_of_nonneg_left h₆ hK.le
  change c.h^2+Ordered.dispersion (rising_weak M soft (c.path_rising hw)) hd b r+_ ≤ _
  linarith only [h₂,h₃,h₄,h₅,h₇]

end Contact
end Rate
end Visibility

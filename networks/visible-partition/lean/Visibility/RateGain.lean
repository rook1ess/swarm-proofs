module
public import Visibility.RateLayers
public import Visibility.GroupsPins

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
What a single noisy mark adds to the squares of posterior means: at least the
squares of the covariances with the marked quantity. After the mark these
covariances have grown by at most a constant factor.
-/
namespace Inside
open Pin MarkFlow

variable {X O I : Type*} [Fintype X] [Fintype O] [DecidableEq O] [Nonempty O] [Fintype I]

/-- A noisy copy of the quantity `θ`. -/
def mark (θ : X → O) : Side X O := along (noisy : Side O O) θ

omit [Fintype X] in
theorem mark_weight (θ : X → O) (x : X) (y : O) :
    ((mark θ).kernel x).weight y = scale O*(1+indic θ y x) := rfl

theorem mark_output (θ : X → O) (P : FiniteLaw X) (y : O) :
    (P.output (mark θ).kernel).weight y = scale O*(1+P.expect (indic θ y)) := by
  change P.expect (fun x => ((mark θ).kernel x).weight y) = _
  simp only [mark_weight,expect_mul_left,expect_add,expect_const]

omit [Nonempty O] in
omit [Fintype O] in
theorem indic_unit (θ : X → O) (P : FiniteLaw X) (y : O) :
    P.expect (indic θ y) ∈ Set.Icc (0:ℝ) 1 :=
  Weighted.bounded_mean P fun x => by unfold indic; split <;> simp

theorem mark_mean (θ : X → O) (P : FiniteLaw X) (y : O) (f : X → ℝ) :
    (P.posterior (mark θ).kernel y).expect f =
      P.expect f+P.covariance f (indic θ y)/(1+P.expect (indic θ y)) := by
  have hs := scale_pos O
  have hp := (indic_unit θ P y).1
  have h := Split.weigh P (mark θ).kernel y f
  have h₁ : P.expect (fun x => f x*((mark θ).kernel x).weight y) =
      scale O*(P.expect f+P.expect fun x => f x*indic θ y x) := by
    rw [← expect_add,← expect_mul_left]
    refine expect_congr _ fun x => ?_
    rw [mark_weight]
    ring
  rw [mark_output,h₁] at h
  have h₂ : (1+P.expect (indic θ y)) ≠ 0 := by positivity
  rw [covariance]
  field_simp
  have h₃ := mul_left_cancel₀ hs.ne' (by rw [← mul_assoc];exact h :
    scale O*((1+P.expect (indic θ y))*(P.posterior (mark θ).kernel y).expect f) =
      scale O*(P.expect f+P.expect fun x => f x*indic θ y x))
  linarith

/-- The squared covariances of `f` with the marked quantity. -/
def spreadOf (θ : X → O) (f : X → ℝ) : Eval X := fun P => ∑ y, P.covariance f (indic θ y)^2

omit [Nonempty O] in
theorem spreadOf_nonneg (θ : X → O) (f : X → ℝ) (P : FiniteLaw X) : 0 ≤ spreadOf θ f P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty O] in
omit [Fintype X] in
theorem indic_sum (θ : X → O) (x : X) : ∑ y, indic θ y x = 1 := by simp [indic]

omit [Nonempty O] in
theorem covariance_row (θ : X → O) (f : X → ℝ) (P : FiniteLaw X) :
    ∑ y, P.covariance f (indic θ y) = 0 := by
  simp only [covariance,Finset.sum_sub_distrib,← Finset.mul_sum,← expect_fintype_sum,indic_sum,
    expect_const,mul_one,sub_self]

/-- One mark adds at least the squared covariances. -/
theorem mark_gain (θ : X → O) (f : X → ℝ) (P : FiniteLaw X) :
    scale O/2*spreadOf θ f P ≤
      condition (mark θ).kernel (fun Q => Q.expect f^2) P-P.expect f^2 := by
  have hs := scale_pos O
  let m := P.expect f
  let p := fun y => P.expect (indic θ y)
  let c := fun y => P.covariance f (indic θ y)
  have hp (y : O) : 0 ≤ p y := (indic_unit θ P y).1
  have hp' (y : O) : p y ≤ 1 := (indic_unit θ P y).2
  have h₁ : ∑ y, scale O*(1+p y) = 1 := by
    have h := (P.output (mark θ).kernel).total
    simpa only [mark_output] using h
  have h₂ : condition (mark θ).kernel (fun Q => Q.expect f^2) P =
      m^2+∑ y, scale O*(c y^2/(1+p y)) := by
    change ∑ y, (P.output (mark θ).kernel).weight y*
      (P.posterior (mark θ).kernel y).expect f^2 = _
    have h₃ (y : O) : (P.output (mark θ).kernel).weight y*
        (P.posterior (mark θ).kernel y).expect f^2 =
        scale O*(1+p y)*m^2+2*m*scale O*c y+scale O*(c y^2/(1+p y)) := by
      rw [mark_output,mark_mean]
      have : 1+p y ≠ 0 := by have := hp y;positivity
      change scale O*(1+p y)*(m+c y/(1+p y))^2 = _
      field_simp
      ring
    simp only [h₃]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,h₁,← Finset.mul_sum,
      covariance_row θ f P]
    ring
  rw [h₂,add_sub_cancel_left,spreadOf,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hp y;positivity)
    (by linarith [hp' y])

theorem mark_covariance (θ : X → O) (P : FiniteLaw X) (z y : O) (f : X → ℝ) :
    (P.posterior (mark θ).kernel z).covariance f (indic θ y) =
      (1+if y = z then 1 else 0)/(1+P.expect (indic θ z))*(P.covariance f (indic θ y)-
        P.expect (indic θ y)*P.covariance f (indic θ z)/(1+P.expect (indic θ z))) := by
  have hp := (indic_unit θ P z).1
  have h₀ : 1+P.expect (indic θ z) ≠ 0 := by positivity
  have h₁ (g : X → ℝ) (y : O) : P.expect (fun x => g x*indic θ y x*indic θ z x) =
      (if y = z then 1 else 0)*P.expect fun x => g x*indic θ y x := by
    rw [← expect_mul_left]
    refine expect_congr _ fun x => ?_
    unfold indic
    by_cases h : y = z
    · subst h
      by_cases h' : θ x = y <;> simp [h']
    · by_cases h' : θ x = y
      · have : θ x ≠ z := fun h'' => h (h'.symm.trans h'')
        simp [this,h]
      · simp [h']
  have h₂ := h₁ f y
  have h₃ := h₁ (fun _ => 1) y
  simp only [one_mul] at h₃
  rw [covariance,mark_mean,mark_mean,mark_mean]
  simp only [covariance,h₂,h₃]
  field_simp
  ring

/-- After one mark the squared covariances are at most sixteen times larger. -/
theorem mark_after (θ : X → O) (f : X → ℝ) (P : FiniteLaw X) (z : O) :
    spreadOf θ f (P.posterior (mark θ).kernel z) ≤ 16*spreadOf θ f P := by
  let p := fun y => P.expect (indic θ y)
  let c := fun y => P.covariance f (indic θ y)
  have hp (y : O) : 0 ≤ p y := (indic_unit θ P y).1
  have hp' (y : O) : p y ≤ 1 := (indic_unit θ P y).2
  have hs : ∑ y, p y = 1 := by
    unfold p
    rw [← expect_fintype_sum]
    simp only [indic_sum,expect_const]
  have h (y : O) : (P.posterior (mark θ).kernel z).covariance f (indic θ y)^2 ≤
      8*c y^2+8*(p y*c z^2) := by
    rw [mark_covariance]
    have h₀ : 0 < 1+p z := by have := hp z;positivity
    have h₁ : ((1+if y = z then (1:ℝ) else 0)/(1+p z))^2 ≤ 4 := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      have h₂ : (1+if y = z then (1:ℝ) else 0)^2 ≤ 4 := by split <;> norm_num
      have h₃ : 1 ≤ (1+p z)^2 := one_le_pow₀ (by linarith [hp z])
      linarith
    have h₂ : (c y-p y*c z/(1+p z))^2 ≤ 2*c y^2+2*(p y*c z^2) := by
      have h₃ : (p y*c z/(1+p z))^2 ≤ p y*c z^2 := by
        rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
        have h₄ : p y^2 ≤ p y := by nlinarith only [hp y,hp' y]
        have h₅ : 1 ≤ (1+p z)^2 := one_le_pow₀ (by linarith [hp z])
        calc
          _ ≤ p y*c z^2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
          _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (hp y) (sq_nonneg _)) h₅
      nlinarith only [h₃,sq_nonneg (c y+p y*c z/(1+p z))]
    rw [mul_pow]
    change ((1+if y = z then (1:ℝ) else 0)/(1+p z))^2*(c y-p y*c z/(1+p z))^2 ≤ _
    calc
      _ ≤ 4*(2*c y^2+2*(p y*c z^2)) := mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  apply (Finset.sum_le_sum fun y _ => h y).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
  have h₁ : c z^2 ≤ ∑ y, c y^2 :=
    Finset.single_le_sum (f := fun y => c y^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
  change 8*(∑ y, c y^2)+8*c z^2 ≤ 16*∑ y, c y^2
  linarith

/-! ### Sums of squares -/

def energyOf (F : I → X → ℝ) : Eval X := fun P => ∑ i, P.expect (F i)^2

def spreadsOf (θ : X → O) (F : I → X → ℝ) : Eval X := fun P => ∑ i, spreadOf θ (F i) P

omit [Nonempty O] in
theorem spreadsOf_nonneg (θ : X → O) (F : I → X → ℝ) (P : FiniteLaw X) : 0 ≤ spreadsOf θ F P :=
  Finset.sum_nonneg fun _ _ => spreadOf_nonneg _ _ _

theorem energy_gain (θ : X → O) (F : I → X → ℝ) (P : FiniteLaw X) :
    scale O/2*spreadsOf θ F P ≤ condition (mark θ).kernel (energyOf F) P-energyOf F P := by
  have h : condition (mark θ).kernel (energyOf F) P =
      ∑ i, condition (mark θ).kernel (fun Q => Q.expect (F i)^2) P := by
    unfold condition energyOf
    rw [expect_fintype_sum]
  rw [h,spreadsOf,energyOf,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => mark_gain θ (F i) P

theorem spreads_keep (θ : X → O) (F : I → X → ℝ) (P : FiniteLaw X) :
    condition (mark θ).kernel (spreadsOf θ F) P ≤ 16*spreadsOf θ F P := by
  have h (z : O) : spreadsOf θ F (P.posterior (mark θ).kernel z) ≤ 16*spreadsOf θ F P := by
    unfold spreadsOf
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mark_after θ (F i) P z
  exact (expect_mono _ h).trans_eq (expect_const _ _)

/-- Squares of posterior means grow with the data. -/
theorem energy_grows {Y : Type*} [Fintype Y] (K : X → FiniteLaw Y) (F : I → X → ℝ)
    (P : FiniteLaw X) : energyOf F P ≤ condition K (energyOf F) P := by
  unfold condition energyOf
  rw [expect_fintype_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sq_expect_le_expect_sq (P.output K) fun y => (P.posterior K y).expect (F i)
  rwa [replica_marginal] at h

end Inside
end Visibility

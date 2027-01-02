module
public import Visibility.TailsMoment
public import Visibility.ColumnIso

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Two inequalities for the mean information of the marks under a weight of the
data. Adding one more layer of marks bounds it from above, and the last layer of
the data, revealed one vertex after the other, bounds it from below. In the lower
bound the error of the sequential predictions appears with a favourable sign. -/

set_option linter.unusedSectionVars false

namespace Side
open Pin Real
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem Iso.score_eq {W : Side X Y} {V : Side X Z} (h : W.Iso V) (P : FiniteLaw X) (y : Y) :
    W.score P y = V.score P (h.e y) := by
  rw [score,score,h.output,h.base]

theorem split_expect (W : Side X Y) (V : Side X Z) (P : FiniteLaw X) (f : Y × Z → ℝ) :
    (P.output (W.append V).kernel).expect f = (P.output W.kernel).expect fun y =>
      ((P.posterior W.kernel y).output V.kernel).expect fun z => f (y,z) := by
  rw [expect,Fintype.sum_prod_type,expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [W.split_output,mul_assoc]

theorem split_first (W : Side X Y) (V : Side X Z) (P : FiniteLaw X) (f : Y → ℝ) :
    (P.output (W.append V).kernel).expect (fun z => f z.1) = (P.output W.kernel).expect f := by
  rw [split_expect]
  exact expect_congr _ fun y => ((P.posterior W.kernel y).output V.kernel).expect_const (f y)

/-- The information of the truth against a prediction made with another law. -/
theorem predicted_info (W : Side X Y) (Q R : FiniteLaw X) :
    (Q.output W.kernel).expect (W.score R) =
      W.info Q-Pin.KL (Q.output W.kernel) (R.output W.kernel) := by
  rw [info,price,Pin.KL,Pin.KL,← expect_sub]
  refine expect_congr _ fun y => ?_
  have hq := (W.output_pos Q y).ne'
  have hr := (W.output_pos R y).ne'
  have hb := (W.full y).ne'
  rw [score,log_div hr hb,log_div hq hb,log_div hq hr]
  ring

theorem score_le (W : Side X Y) (Q : FiniteLaw X) {B : ℝ} (h : ∀ x y, |W.direct x y| ≤ B)
    (y : Y) : |W.score Q y| ≤ B := by
  have he : exp (W.score Q y) ∈ Set.Icc (exp (-B)) (exp B) := by
    rw [score_exp]
    constructor
    · exact (Q.expect_const _).symm.le.trans
        (Q.expect_mono fun x => exp_le_exp.mpr (abs_le.mp (h x y)).1)
    · exact (Q.expect_mono fun x => exp_le_exp.mpr (abs_le.mp (h x y)).2).trans_eq
        (Q.expect_const _)
  exact abs_le.mpr ⟨exp_le_exp.mp he.1,exp_le_exp.mp he.2⟩

end Side

namespace Tails
open Pin Real Side
variable {X Y Z Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω]
  {P : FiniteLaw X} {N δ η u B : ℝ}

/-- The logarithm of the likelihood has Gaussian tails, for parameters up to `δ`. -/
def Light (P : FiniteLaw X) (A : Side X Ω) (N δ : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ δ →
    (P.output A.kernel).expect (fun y => exp (u*(A.score P y-A.info P))) ≤ exp (N*u^2)

theorem Light.iso {A : Side X Ω} {R : Side X Z} (h : Light P R N δ) (e : A.Iso R) :
    Light P A N δ := by
  intro u hu
  refine Eq.trans_le ?_ (h u hu)
  apply Fintype.sum_equiv e.e
  intro y
  dsimp only
  rw [e.output,e.info_eq,e.score_eq]

section forward
variable (A : Side X Ω) (V : Side X Z) {g : Ω → ℝ}

/-- One more observation bounds the information under a weight from above. -/
theorem forward (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (ha : exp (-η) ≤ (P.output A.kernel).expect g) (h₁ : Light P A N δ)
    (h₂ : Light P (A.append V) N δ) (hu : 0 < u) (hu' : u ≤ δ) :
    (P.output A.kernel).expect (fun y => g y*V.info (P.posterior A.kernel y)) ≤
      (P.output A.kernel).expect g*(condition A.kernel V.info P+2*(N*u+η/u)) := by
  let R := P.output (A.append V).kernel
  let S := P.output A.kernel
  let D₁ := A.info P
  let D₂ := (A.append V).info P
  have hm : R.expect (fun z => g z.1) = S.expect g := split_first A V P g
  have e₁ : R.expect (fun z => g z.1*((A.append V).score P z-D₂)) =
      S.expect (fun y => g y*A.score P y)+
        S.expect (fun y => g y*V.info (P.posterior A.kernel y))-S.expect g*D₂ := by
    have h (z : Ω × Z) : g z.1*((A.append V).score P z-D₂) =
        g z.1*(A.append V).score P z-g z.1*D₂ := mul_sub _ _ _
    rw [expect_congr _ h,expect_sub,expect_mul_right,hm]
    congr 1
    change (P.output (A.append V).kernel).expect _ = _
    rw [split_expect,← expect_add]
    refine expect_congr _ fun y => ?_
    have h (z : Z) : g y*(A.append V).score P (y,z) =
        g y*A.score P y+g y*V.score (P.posterior A.kernel y) z := by
      rw [score_append]
      ring
    rw [expect_congr _ h,expect_add,expect_const,expect_mul_left,score_mean]
  have e₂ : S.expect (fun y => g y*(-(A.score P y-D₁))) =
      S.expect g*D₁-S.expect (fun y => g y*A.score P y) := by
    rw [← expect_mul_right,← expect_sub]
    exact expect_congr _ fun y => by ring
  have hδ : |u| ≤ δ := by rwa [abs_of_pos hu]
  have b₁ := weighted R (g := fun z => g z.1) (fun z => hg z.1) (by rw [hm]; exact ha) (h₂ u hδ)
  have b₂ := weighted S (f := fun y => -(A.score P y-D₁)) (u := u) (N := N) hg ha (by
    have := h₁ (-u) (by rwa [abs_neg])
    rw [neg_sq] at this
    refine Eq.trans_le (expect_congr _ fun y => ?_) this
    congr 1
    ring)
  rw [hm,e₁] at b₁
  rw [e₂] at b₂
  have hc : D₂ = D₁+condition A.kernel V.info P := A.append_info V P
  have hs : u*(S.expect (fun y => g y*V.info (P.posterior A.kernel y))) ≤
      u*(S.expect g*(condition A.kernel V.info P+2*(N*u+η/u))) := by
    have h₃ : u*(S.expect g*(condition A.kernel V.info P+2*(N*u+η/u))) =
        u*(S.expect g*condition A.kernel V.info P)+2*(S.expect g*(N*u^2+η)) := by
      field_simp
    rw [h₃]
    rw [hc] at b₁
    linarith
  exact le_of_mul_le_mul_left hs hu

end forward

section window

/-- The posterior law before each of the observations of a list. -/
def before : {n : ℕ} → (Fin n → Side X Y) → FiniteLaw X → (Fin n → Y) → Fin n → FiniteLaw X
  | 0, _, _, _ => fun i => i.elim0
  | _+1, W, P, y => Fin.cons P
      (before (fun i => W i.succ) (P.posterior (W 0).kernel (y 0)) (fun i => y i.succ))

theorem before_zero {n : ℕ} (W : Fin (n+1) → Side X Y) (P : FiniteLaw X) (y : Fin (n+1) → Y) :
    before W P y 0 = P := rfl

theorem before_succ {n : ℕ} (W : Fin (n+1) → Side X Y) (P : FiniteLaw X) (y : Fin (n+1) → Y)
    (i : Fin n) : before W P y i.succ =
      before (fun i => W i.succ) (P.posterior (W 0).kernel (y 0)) (fun i => y i.succ) i := rfl

theorem score_tensor {n : ℕ} (W : Fin n → Side X Y) (P : FiniteLaw X) (y : Fin n → Y) :
    (tensor W).score P y = ∑ i, (W i).score (before W P y i) (y i) := by
  induction n generalizing P with
  | zero =>
    have h₁ : (P.output (tensor W).kernel).weight y = 1 := by
      change P.expect (fun x => ∏ i, ((W i).kernel x).weight (y i)) = 1
      simp
    have h₂ : (tensor W).base.weight y = 1 := by
      change (∏ i, (W i).base.weight (y i)) = 1
      simp
    rw [Side.score,h₁,h₂]
    simp
  | succ n ih =>
    have h := (split_tensor W).score_eq P (y 0,fun i => y i.succ)
    have he : (split_tensor W).e (y 0,fun i => y i.succ) = y :=
      (Fin.consEquiv (n := n) (fun _ => Y)).apply_symm_apply y
    rw [he,score_append,ih] at h
    rw [← h,Fin.sum_univ_succ]
    rfl

theorem pi_cons {n : ℕ} (p : Fin (n+1) → FiniteLaw Y) (f : (Fin (n+1) → Y) → ℝ) :
    (FiniteLaw.pi p).expect f = (p 0).expect fun a =>
      (FiniteLaw.pi fun i : Fin n => p i.succ).expect fun z =>
        f (Fin.cons (α := fun _ => Y) a z) := by
  let e := Fin.consEquiv (n := n) (fun _ => Y)
  rw [expect,← e.sum_comp,Fintype.sum_prod_type]
  simp only [expect,FiniteLaw.pi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  change (∏ j, (p j).weight (Fin.cons (α := fun _ => Y) a z j))*f (Fin.cons a z) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

/-- What the sequential predictions gain beyond their conditional mean. -/
def surplus {n : ℕ} (W : Fin n → Side X Y) (P : FiniteLaw X) (x : X) (y : Fin n → Y) : ℝ :=
  ∑ i, ((W i).score (before W P y i) (y i)-
    ((W i).kernel x).expect ((W i).score (before W P y i)))

theorem surplus_exp {n : ℕ} (W : Fin n → Side X Y) (hB : 0 < B)
    (h : ∀ i Q y, |(W i).score Q y| ≤ B) (P : FiniteLaw X) (x : X) (u : ℝ) :
    ((tensor W).kernel x).expect (fun y => exp (u*surplus W P x y)) ≤
      exp (n*(2*B^2)*u^2) := by
  induction n generalizing P with
  | zero => simp [surplus]
  | succ n ih =>
    let p := (W 0).kernel x
    let s := (W 0).score P
    change (FiniteLaw.pi fun i => (W i).kernel x).expect _ ≤ _
    rw [pi_cons]
    have h₁ (a : Y) : (FiniteLaw.pi fun i : Fin n => (W i.succ).kernel x).expect
        (fun z => exp (u*surplus W P x (Fin.cons (α := fun _ => Y) a z))) ≤
        exp (u*(s a-p.expect s))*exp (n*(2*B^2)*u^2) := by
      have he (z : Fin n → Y) : exp (u*surplus W P x (Fin.cons (α := fun _ => Y) a z)) =
          exp (u*(s a-p.expect s))*exp (u*surplus (fun i => W i.succ)
            (P.posterior (W 0).kernel a) x z) := by
        rw [← exp_add,← mul_add]
        congr 2
        rw [surplus,Fin.sum_univ_succ]
        rfl
      simp only [he,expect_mul_left]
      exact mul_le_mul_of_nonneg_left (ih (fun i => W i.succ) (fun i => h i.succ) _)
        (exp_pos _).le
    apply ((W 0).kernel x).expect_mono h₁ |>.trans
    rw [expect_mul_right]
    have hs (a : Y) : |s a-p.expect s| ≤ 2*B := by
      have h₂ := h 0 P a
      have h₃ := p.abs_expect_le (h 0 P)
      calc
        _ ≤ |s a|+|p.expect s| := abs_sub _ _
        _ ≤ _ := by linarith
    have h₂ := Twin.centered_exp p (by positivity : 0 < 2*B) hs
      (by rw [expect_sub,expect_const,sub_self]) u
    apply (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans_eq
    rw [← exp_add]
    congr 1
    push_cast
    ring

variable {n : ℕ} (A : Side X Ω) (W : Fin n → Side X Y) (E : Side X Z)
  {g : (Ω × (Fin n → Y)) × Z → ℝ}

/-- The errors of the sequential predictions, seen from the whole data. -/
def missed (P : FiniteLaw X) (z : (Ω × (Fin n → Y)) × Z) : ℝ :=
  ∑ i, Pin.KL ((P.posterior ((A.append (tensor W)).append E).kernel z).output (W i).kernel)
    ((before W (P.posterior A.kernel z.1.1) z.1.2 i).output (W i).kernel)

/-- The last layer but one bounds the information under a weight from below. -/
theorem backward (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (ha : exp (-η) ≤ (P.output ((A.append (tensor W)).append E).kernel).expect g)
    (h₀ : Light P A N δ) (h₁ : Light P (A.append (tensor W)) N δ) (hB : 0 < B)
    (h : ∀ i Q y, |(W i).score Q y| ≤ B) (hu : 0 < u) (hu' : u ≤ δ) :
    (P.output ((A.append (tensor W)).append E).kernel).expect g*
        (condition A.kernel (tensor W).info P-(2*(N*u+η/u)+(n*(2*B^2)*u+η/u)))+
      (P.output ((A.append (tensor W)).append E).kernel).expect
        (fun z => g z*missed A W E P z) ≤
      (P.output ((A.append (tensor W)).append E).kernel).expect (fun z => g z*
        ∑ i, (W i).info (P.posterior ((A.append (tensor W)).append E).kernel z)) := by
  let D := (A.append (tensor W)).append E
  let O := P.output D.kernel
  let J := P.bind D.kernel
  let D₀ := A.info P
  let D₁ := (A.append (tensor W)).info P
  let m := O.expect g
  let f₀ := fun z : (Ω × (Fin n → Y)) × Z => A.score P z.1.1-D₀
  let f₁ := fun z : (Ω × (Fin n → Y)) × Z => -((A.append (tensor W)).score P z.1-D₁)
  let σ := fun (x : X) (w : Ω × (Fin n → Y)) => surplus W (P.posterior A.kernel w.1) x w.2
  let s := fun z : X × ((Ω × (Fin n → Y)) × Z) => σ z.1 z.2.1
  have hJ (f : (Ω × (Fin n → Y)) × Z → ℝ) : J.expect (fun z => f z.2) = O.expect f := by
    change (P.bind D.kernel).expect _ = _
    rw [expect_bind,output_expect]
  have hδ : |u| ≤ δ := by rwa [abs_of_pos hu]
  have hA (f : Ω → ℝ) : O.expect (fun z => f z.1.1) = (P.output A.kernel).expect f :=
    (split_first (A.append (tensor W)) E P fun z => f z.1).trans (split_first A (tensor W) P f)
  have hT (f : Ω × (Fin n → Y) → ℝ) :
      O.expect (fun z => f z.1) = (P.output (A.append (tensor W)).kernel).expect f :=
    split_first (A.append (tensor W)) E P f
  have b₀ : u*O.expect (fun z => g z*f₀ z) ≤ m*(N*u^2+η) :=
    weighted O hg ha ((hA fun ω => exp (u*(A.score P ω-A.info P))).trans_le (h₀ u hδ))
  have b₁ : u*O.expect (fun z => g z*f₁ z) ≤ m*(N*u^2+η) := by
    apply weighted O hg ha
    have h₃ := h₁ (-u) (by rwa [abs_neg])
    rw [neg_sq] at h₃
    refine Eq.trans_le ?_ h₃
    refine Eq.trans (expect_congr _ fun z => ?_)
      (hT fun z => exp (-u*((A.append (tensor W)).score P z-(A.append (tensor W)).info P)))
    congr 1
    change u*(-_) = -u*_
    ring
  have b₂ : u*J.expect (fun z => g z.2*s z) ≤ m*(n*(2*B^2)*u^2+η) := by
    have hm : J.expect (fun z => g z.2) = m := hJ g
    rw [← hm]
    apply weighted J (fun z => hg z.2) (by rw [hm]; exact ha)
    have h₄ (x : X) : (D.kernel x).expect (fun z => exp (u*s (x,z))) =
        (A.kernel x).expect fun ω => ((tensor W).kernel x).expect fun y =>
          exp (u*surplus W (P.posterior A.kernel ω) x y) := by
      refine (expect_bind ((A.kernel x).bind fun _ => (tensor W).kernel x) (fun _ => E.kernel x)
        fun z => exp (u*s (x,z))).trans ?_
      refine (expect_congr _ fun w => (E.kernel x).expect_const (exp (u*σ x w))).trans ?_
      exact expect_bind (A.kernel x) (fun _ => (tensor W).kernel x) fun w => exp (u*σ x w)
    refine (expect_bind P D.kernel fun z => exp (u*s z)).trans_le ?_
    refine (P.expect_mono fun x => ?_).trans (P.expect_const _).le
    rw [h₄]
    exact ((A.kernel x).expect_mono fun ω => surplus_exp W hB h (P.posterior A.kernel ω) x u).trans
      ((A.kernel x).expect_const _).le
  have he : O.expect (fun z => g z*((A.append (tensor W)).score P z.1-A.score P z.1.1)) =
      J.expect (fun z => g z.2*s z)+O.expect (fun z => g z*
        ((∑ i, (W i).info (P.posterior D.kernel z))-missed A W E P z)) := by
    let q := fun (x : X) (z : (Ω × (Fin n → Y)) × Z) =>
      ∑ i, ((W i).kernel x).expect ((W i).score (before W (P.posterior A.kernel z.1.1) z.1.2 i))
    have h₂ : O.expect (fun z => g z*
        ((∑ i, (W i).info (P.posterior D.kernel z))-missed A W E P z)) =
        J.expect (fun z => g z.2*q z.1 z.2) := by
      change _ = (P.bind D.kernel).expect _
      rw [expect_bind]
      refine Eq.trans (expect_congr _ fun z => ?_) (P.disintegrate D.kernel fun x z => g z*q x z)
      rw [expect_mul_left]
      congr 1
      unfold q missed
      rw [← Finset.sum_sub_distrib,expect_fintype_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← predicted_info,output_expect]
    rw [h₂,← expect_add,← hJ]
    refine expect_congr _ fun z => ?_
    rw [← mul_add]
    congr 1
    change (A.append (tensor W)).score P (z.2.1.1,z.2.1.2)-_ = _
    rw [score_append,add_sub_cancel_left,score_tensor]
    unfold s σ q surplus
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : D₁ = D₀+condition A.kernel (tensor W).info P := A.append_info _ P
  have e₁ : O.expect (fun z => g z*f₀ z)+O.expect (fun z => g z*f₁ z) =
      m*(D₁-D₀)-O.expect (fun z => g z*((A.append (tensor W)).score P z.1-A.score P z.1.1)) := by
    unfold m
    rw [← expect_mul_right,← expect_sub,← expect_add]
    refine expect_congr _ fun z => ?_
    unfold f₀ f₁
    ring
  have e₂ : O.expect (fun z => g z*
      ((∑ i, (W i).info (P.posterior D.kernel z))-missed A W E P z)) =
      O.expect (fun z => g z*∑ i, (W i).info (P.posterior D.kernel z))-
        O.expect (fun z => g z*missed A W E P z) := by
    rw [← expect_sub]
    exact expect_congr _ fun z => mul_sub _ _ _
  change m*(_-_)+O.expect (fun z => g z*missed A W E P z) ≤
    O.expect (fun z => g z*∑ i, (W i).info (P.posterior D.kernel z))
  apply le_of_mul_le_mul_left _ hu
  have e₃ : u*(m*(condition A.kernel (tensor W).info P-
      (2*(N*u+η/u)+(n*(2*B^2)*u+η/u)))+O.expect (fun z => g z*missed A W E P z)) =
      u*(m*condition A.kernel (tensor W).info P)-2*(m*(N*u^2+η))-m*(n*(2*B^2)*u^2+η)+
        u*O.expect (fun z => g z*missed A W E P z) := by
    field_simp
    ring
  rw [e₃]
  rw [he,e₂,hc,add_sub_cancel_left] at e₁
  have e₄ := congrArg (fun r => u*r) e₁
  simp only [mul_add,mul_sub] at e₄ b₀ b₁ b₂ ⊢
  linarith

end window

end Tails
end Visibility

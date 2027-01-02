module
public import Visibility.GroupsMarks
public import Visibility.SplitSide
public import Visibility.GatedChannel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Marks that are switched on independently with the same rate. The mean of a
functional is differentiable in the rate, and its derivative is at least a
multiple of what a single mark adds.
-/
namespace Inside
open Pin Twin Astra.Binary

section abstract
variable {X : Type*} [Fintype X]

/-- A positive linear mean of functionals of the posterior. -/
structure Mean (T : Eval X → ℝ) : Prop where
  mono : ∀ {F G : Eval X}, (∀ P, F P ≤ G P) → T F ≤ T G
  add : ∀ F G : Eval X, T (fun P => F P+G P) = T F+T G
  mul : ∀ (r : ℝ) (F : Eval X), T (fun P => r*F P) = r*T F

variable {T : Eval X → ℝ}

theorem Mean.sub (h : Mean T) (F G : Eval X) : T (fun P => F P-G P) = T F-T G := by
  have h₁ := h.add F fun P => (-1)*G P
  rw [h.mul] at h₁
  have h₂ : (fun P => F P-G P) = fun P => F P+(-1)*G P := by
    funext P
    ring
  rw [h₂,h₁]
  ring

theorem Mean.zero (h : Mean T) : T (fun _ => 0) = 0 := by
  have h₁ := h.mul 0 fun _ => 0
  simpa using h₁

theorem Mean.sum (h : Mean T) {I : Type*} (A : Finset I) (F : I → Eval X) :
    T (fun P => ∑ i ∈ A, F i P) = ∑ i ∈ A, T (F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    rw [h.add,ih]

theorem Mean.expect (h : Mean T) {I : Type*} [Fintype I] (p : FiniteLaw I) (F : I → Eval X) :
    T (fun P => p.expect fun i => F i P) = p.expect fun i => T (F i) := by
  unfold FiniteLaw.expect
  rw [h.sum]
  exact Finset.sum_congr rfl fun i _ => h.mul _ _

theorem Mean.nonneg (h : Mean T) {F : Eval X} (hF : ∀ P, 0 ≤ F P) : 0 ≤ T F := by
  rw [← h.zero]
  exact h.mono hF

theorem mean_condition (h : Mean T) {Y : Type*} [Fintype Y] (K : X → FiniteLaw Y) :
    Mean fun F => T (condition K F) where
  mono hF := h.mono fun P => expect_mono _ fun _ => hF _
  add F G := by
    have he : condition K (fun P => F P+G P) = fun P => condition K F P+condition K G P := by
      funext P
      exact expect_add _ _ _
    rw [he,h.add]
  mul r F := by
    have he : condition K (fun P => r*F P) = fun P => r*condition K F P := by
      funext P
      exact expect_mul_left _ _ _
    rw [he,h.mul]

theorem mean_weighted {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {T : I → Eval X → ℝ} (h : ∀ i, Mean (T i)) : Mean fun F => ∑ i, w i*T i F where
  mono hF := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).mono hF) (hw i)
  add F G := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).add,mul_add]
  mul r F := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).mul];ring

variable {S : Type*} [Fintype S] [DecidableEq S] {Z : S → Type*} [∀ s, Fintype (Z s)]
  (H : ∀ s, Side X (Z s))

/-- The mean over independent switches and the marks that are on. -/
def sift (p : ℝ) (Φ : Eval X) : Eval X := fun P =>
  (coins fun _ : S => p).expect fun B => condition (shown H B).kernel Φ P

theorem condition_toggle {B : Obs S} {s : S} (hs : B s = false) (Φ : Eval X) :
    condition (shown H (toggle s B)).kernel Φ =
      condition (shown H B).kernel (condition (H s).kernel Φ) := by
  have h := shown_toggle H hs (fun P _ => Φ P)
  have h₁ : twin (H s).kernel (H s).kernel (fun P _ => Φ P) =
      fun P _ => condition (H s).kernel Φ P := by
    funext P Q
    exact twin_left _ _ _ _ _
  rw [h₁] at h
  funext P
  have h₂ := congrFun (congrFun h P) P
  rwa [twin_left,twin_left] at h₂

theorem mean_sift (h : Mean T) (p : ℝ) : Mean fun Φ => T (sift H p Φ) := by
  have he (Φ : Eval X) : T (sift H p Φ) = ∑ B, (coins fun _ : S => p).weight B*
      T (condition (shown H B).kernel Φ) := h.expect _ _
  simp only [he]
  exact mean_weighted (fun B => (coins fun _ : S => p).nonneg B)
    fun B => mean_condition h (shown H B).kernel

/-- A mark that is off accounts for a fixed share of what one more mark can add. -/
theorem sift_free {q c : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (s : S) {Λ : Eval X}
    (h₀ : ∀ P, 0 ≤ Λ P) (h : ∀ P, condition (H s).kernel Λ P ≤ c*Λ P) (P : FiniteLaw X) :
    sift H q Λ P ≤ (1+c*q)*(coins fun _ : S => q).expect fun B =>
      if B s then 0 else 1/(1-q)*condition (shown H B).kernel Λ P := by
  have hh := switch_pay H hq s (F := fun P _ => Λ P) (G := fun P _ => Λ P) (c := 1+c*q)
    (fun P Q => by
      rw [twin_left]
      have h₁ := mul_le_mul_of_nonneg_left (h P) hq.1.le
      have h₂ := mul_nonneg hq.1.le (h₀ P)
      linarith) P P
  unfold averaged at hh
  simp only [twin_left] at hh
  exact hh

theorem sift_growth (hT : Mean T) {Φ : Eval X} {Λ : S → Eval X} {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : 0 ≤ c) (h₀ : ∀ s P, 0 ≤ Λ s P)
    (h₁ : ∀ s P, κ*Λ s P ≤ condition (H s).kernel Φ P-Φ P)
    (h₂ : ∀ s P, condition (H s).kernel (Λ s) P ≤ c*Λ s P) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ∃ D, HasDerivAt (fun q => T (sift H q Φ)) D p ∧
      κ/(1+c)*T (sift H p fun P => ∑ s, Λ s P) ≤ D := by
  let f := fun B : Obs S => T (condition (shown H B).kernel Φ)
  let g := fun (s : S) (B : Obs S) => T (condition (shown H B).kernel (Λ s))
  have hp' : 0 < 1-p := sub_pos.mpr hp.2
  have hd := coins_deriv (p := fun (r : ℝ) (_ : S) => r) (v := fun _ => 1) (f := fun _ => f)
    (f' := fun _ => 0) (s := p) (fun _ => hp) (fun _ => hasDerivAt_id p)
    (fun B => hasDerivAt_const p (f B))
  rw [expect_const,zero_add] at hd
  have he (q : ℝ) : T (sift H q Φ) = (coins fun _ : S => q).expect f := hT.expect _ _
  simp only [he]
  refine ⟨_,hd,?_⟩
  have h₃ (B : Obs S) : ∑ s, (if B s then 0 else 1/(1-p)*(κ*g s B)) ≤
      Twin.missing (fun _ => 1) (fun _ => p) f B := by
    unfold Twin.missing
    apply Finset.sum_le_sum
    intro s _
    cases hB : B s
    · simp only [Bool.false_eq_true,↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f g
      rw [condition_toggle H hB,← hT.sub,← hT.mul]
      apply hT.mono
      intro P
      unfold condition
      rw [← expect_mul_left,← expect_sub]
      exact expect_mono _ fun y => h₁ s _
    · simp
  have h₄ (s : S) : T (sift H p (Λ s)) ≤ (1+c)*(coins fun _ : S => p).expect fun B =>
      if B s then 0 else 1/(1-p)*g s B := by
    have h := hT.mono (sift_free H hp s (h₀ s) (h₂ s))
    have hr : T (fun P => (1+c*p)*(coins fun _ : S => p).expect fun B =>
        if B s then 0 else 1/(1-p)*condition (shown H B).kernel (Λ s) P) =
        (1+c*p)*(coins fun _ : S => p).expect fun B => if B s then 0 else 1/(1-p)*g s B := by
      rw [hT.mul,hT.expect]
      congr 2
      funext B
      cases B s
      · simpa using hT.mul _ _
      · simpa using hT.zero
    rw [hr] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right
    · have := mul_le_mul_of_nonneg_left hp.2.le hc
      linarith
    · apply expect_nonneg
      intro B
      split
      · exact le_rfl
      · exact mul_nonneg (by positivity) (hT.nonneg fun P => expect_nonneg _ fun _ => h₀ s _)
  have h₅ : T (sift H p fun P => ∑ s, Λ s P) ≤ (1+c)*∑ s, (coins fun _ : S => p).expect fun B =>
      if B s then 0 else 1/(1-p)*g s B := by
    rw [(mean_sift H hT p).sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => h₄ s
  have h₆ := expect_mono (coins fun _ : S => p) h₃
  refine le_trans ?_ h₆
  have h₇ : (coins fun _ : S => p).expect (fun B => ∑ s, if B s then 0 else
      1/(1-p)*(κ*g s B)) = κ*∑ s, (coins fun _ : S => p).expect fun B =>
        if B s then 0 else 1/(1-p)*g s B := by
    rw [expect_fintype_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← expect_mul_left]
    refine expect_congr _ fun B => ?_
    split
    · simp
    · ring
  rw [h₇,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ κ*((1+c)*∑ s, (coins fun _ : S => p).expect fun B =>
        if B s then 0 else 1/(1-p)*g s B) := mul_le_mul_of_nonneg_left h₅ hκ
    _ = _ := by ring

/-- More marks increase the mean of a functional that every mark increases. -/
theorem sift_monotone (hT : Mean T) {Φ : Eval X}
    (h : ∀ s P, Φ P ≤ condition (H s).kernel Φ P) {p q : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hpq : p ≤ q) : T (sift H p Φ) ≤ T (sift H q Φ) := by
  have hd (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) := sift_growth H hT (Φ := Φ) (Λ := fun _ _ => 0)
    (κ := 0) (c := 0) le_rfl le_rfl (fun _ _ => le_rfl) (fun s P => by linarith [h s P])
    (fun s P => by simp [condition]) hr
  have hm : MonotoneOn (fun r => T (sift H r Φ)) (Set.Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro r hr
      obtain ⟨D,hD,-⟩ := hd r hr
      exact hD.continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioo] at hr
      obtain ⟨D,hD,-⟩ := hd r hr
      exact hD.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioo] at hr
      obtain ⟨D,hD,hD₀⟩ := hd r hr
      rw [hD.deriv]
      simpa using hD₀
  exact hm hp hq hpq

end abstract
end Inside
end Visibility

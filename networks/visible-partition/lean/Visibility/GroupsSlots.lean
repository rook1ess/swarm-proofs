module
public import Visibility.GroupsTwin
public import Visibility.DriftEntropy
public import Visibility.DriftBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Independent marks that are switched on at random. The derivative of a mean
in the switching rates is a sum over the marks that are off. -/

set_option linter.unusedSectionVars false

namespace Twin
open Pin Real Astra.Binary

section coins
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Independent switches with the given rates. -/
abbrev coins (p : S → ℝ) : FiniteLaw (Obs S) := trial p 1

theorem coins_valid {p : S → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) : Valid p 1 := fun i => by
  simpa only [one_mul] using hp i

theorem coins_toggle {p : S → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (g : Obs S) (i : S)
    (hg : g i = false) :
    (coins p).weight (toggle i g) = (coins p).weight g*(p i/(1-p i)) := by
  simpa only [one_mul] using trial_odds (coins_valid hp) g i hg

/-- What the marks that are off would add. -/
def missing (v p : S → ℝ) (f : Obs S → ℝ) (g : Obs S) :=
  ∑ i, if g i then 0 else v i/(1-p i)*(f (toggle i g)-f g)

theorem coins_deriv {p : ℝ → S → ℝ} {v : S → ℝ} {f : ℝ → Obs S → ℝ} {f' : Obs S → ℝ} {s : ℝ}
    (hp : ∀ i, p s i ∈ Set.Ioo (0:ℝ) 1) (hv : ∀ i, HasDerivAt (fun r => p r i) (v i) s)
    (hf : ∀ g, HasDerivAt (fun r => f r g) (f' g) s) :
    HasDerivAt (fun r => (coins (p r)).expect (f r))
      ((coins (p s)).expect f'+(coins (p s)).expect (missing v (p s) (f s))) s := by
  have h : HasDerivAt (fun r => (coins (p r)).expect (f r)) _ s :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun g r => (coins (p r)).weight g*f r g)
      fun g _ => (Drift.trial_changes hv (coins_valid hp) g).mul (hf g)
  refine h.congr_deriv (Eq.symm ?_)
  rw [Finset.sum_add_distrib,add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [Drift.sum_flips]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [missing,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hg : g i
  · simp only [Bool.false_eq_true,↓reduceIte]
    change _ = v i/p s i*(coins (p s)).weight (toggle i g)*_
    rw [coins_toggle hp g i hg]
    have h₁ := (hp i).1.ne'
    have h₂ := (sub_pos.mpr (hp i).2).ne'
    field_simp
  · simp

theorem coins_positive {p : S → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (g : Obs S) :
    0 < (coins p).weight g := trial_pos (coins_valid hp) g

/-- One switch at a time: the mean over a switch that is off. -/
theorem coins_off {p : S → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (i : S) (f : Obs S → ℝ) :
    (coins p).expect f = (coins p).expect fun g =>
      if g i then 0 else f g+p i/(1-p i)*f (toggle i g) := by
  let a := fun g : Obs S => if g i then (coins p).weight g*f g else 0
  let b := fun g : Obs S => if g i then 0 else (coins p).weight g*f g
  have h₁ : (coins p).expect f = ∑ g, (a g+b g) :=
    Finset.sum_congr rfl fun g _ => by cases h : g i <;> simp [a,b,h]
  rw [h₁,Finset.sum_add_distrib,← Equiv.sum_comp (flipBit i) a,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  change a (toggle i g)+b g = _
  cases h : g i
  · simp only [a,b,toggle_same,h,Bool.not_false,↓reduceIte,Bool.false_eq_true]
    rw [coins_toggle hp g i h]
    ring
  · simp [a,b,h]

end coins

section reindex
variable {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y']

theorem posterior_scale (P : FiniteLaw X) {K : X → FiniteLaw Y} {K' : X → FiniteLaw Y'}
    {y : Y} {y' : Y'} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ x, (K x).weight y = c*(K' x).weight y') : P.posterior K y = P.posterior K' y' := by
  have ho : (P.output K).weight y = c*(P.output K').weight y' := by
    change P.expect _ = c*P.expect _
    simp only [h,expect_mul_left]
  apply weights_ext
  intro x
  simp only [posterior,ho,h,mul_eq_zero,hc,false_or]
  split
  · rfl
  · rename_i hn
    field_simp

/-- Renaming the outputs changes nothing. -/
theorem twin_reindex (e : Y ≃ Y') {K K' : X → FiniteLaw Y} {R R' : X → FiniteLaw Y'}
    (h : ∀ x y, (K x).weight y = (R x).weight (e y))
    (h' : ∀ x y, (K' x).weight y = (R' x).weight (e y)) (F : Pair X) :
    twin K K' F = twin R R' F := by
  funext P Q
  rw [twin,twin,expect,expect,← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [posterior_scale P one_ne_zero fun x => (h x y).trans (one_mul _).symm,
    posterior_scale Q one_ne_zero fun x => (h' x y).trans (one_mul _).symm]
  congr 1
  change P.expect _ = P.expect _
  simp only [h]

/-- An output that does not depend on the state. -/
def blank (W : Side X Y) : Side X Y where
  kernel _ := W.base
  base := W.base
  positive _ := W.full
  full := W.full

theorem blank_output (W : Side X Y) (P : FiniteLaw X) :
    P.output (blank W).kernel = W.base := by
  apply weights_ext
  intro y
  change P.expect (fun _ => W.base.weight y) = _
  exact P.expect_const _

theorem blank_posterior (W : Side X Y) (P : FiniteLaw X) (y : Y) :
    P.posterior (blank W).kernel y = P := by
  apply weights_ext
  intro x
  have h := P.bayes (blank W).kernel x y
  rw [blank_output,mul_comm] at h
  exact mul_right_cancel₀ (W.full y).ne' h

theorem twin_blank (W : Side X Y) (F : Pair X) :
    twin (blank W).kernel (blank W).kernel F = F := by
  funext P Q
  simp only [twin,blank_posterior,expect_const]

end reindex

section shown
variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S] {Z : S → Type*}
  [∀ s, Fintype (Z s)] (H : (s : S) → Side X (Z s))

/-- The marks that are on; the others show noise independent of the state. -/
def shown (B : Obs S) : Side X ((s : S) → Z s) where
  kernel x := FiniteLaw.pi fun s => if B s then (H s).kernel x else (H s).base
  base := FiniteLaw.pi fun s => (H s).base
  positive x z := Finset.prod_pos (s := Finset.univ) fun s _ => by
    cases h : B s
    · simpa [h] using (H s).full _
    · simpa [h] using (H s).positive _ _
  full z := Finset.prod_pos (s := Finset.univ) fun s _ => (H s).full _

/-- All marks except one. -/
def others (B : Obs S) (s : S) : Side X ((t : {t // t ≠ s}) → Z t) :=
  shown (fun t : {t // t ≠ s} => H t) fun t => B t

theorem shown_split (B : Obs S) (s : S) (x : X) (z : (t : S) → Z t) :
    ((shown H B).kernel x).weight z =
      (((if B s then H s else blank (H s)).append (others H B s)).kernel x).weight
        (Equiv.piSplitAt s Z z) := by
  change ∏ t, (if B t then (H t).kernel x else (H t).base).weight (z t) =
    ((if B s then H s else blank (H s)).kernel x).weight (z s)*
      ∏ t : {t // t ≠ s}, (if B t then (H t).kernel x else (H t).base).weight (z t)
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun t => (if B t then (H t).kernel x else (H t).base).weight (z t)) s]
  cases B s <;> simp [blank]

theorem twin_split (B : Obs S) (s : S) (F : Pair X) :
    twin (shown H B).kernel (shown H B).kernel F =
      twin (if B s then H s else blank (H s)).kernel (if B s then H s else blank (H s)).kernel
        (twin (others H B s).kernel (others H B s).kernel F) := by
  rw [twin_reindex (Equiv.piSplitAt s Z) (shown_split H B s) (shown_split H B s)]
  funext P Q
  exact twin_append _ _ _ _ _ _ _

/-- Switching on a mark that is off is one more observation. -/
theorem shown_toggle {B : Obs S} {s : S} (hs : B s = false) (F : Pair X) :
    twin (shown H (toggle s B)).kernel (shown H (toggle s B)).kernel F =
      twin (shown H B).kernel (shown H B).kernel (twin (H s).kernel (H s).kernel F) := by
  have ho : others H (toggle s B) s = others H B s := by
    unfold others
    congr 1
    funext t
    exact toggle_ne t.property B
  rw [twin_split H (toggle s B) s,twin_split H B s,ho]
  simp only [toggle_same,hs,Bool.not_false,↓reduceIte,Bool.false_eq_true]
  rw [twin_blank]
  funext P Q
  exact twin_comm _ _ _ _ _ _ _

/-- The mean over the switches and the outputs. -/
def averaged (p : S → ℝ) (F : Pair X) : Pair X := fun P Q =>
  (coins p).expect fun B => twin (shown H B).kernel (shown H B).kernel F P Q

variable {H}

theorem averaged_deriv {p : ℝ → S → ℝ} {v : S → ℝ} {F : ℝ → Pair X} {F' : Pair X} {s : ℝ}
    (hp : ∀ i, p s i ∈ Set.Ioo (0:ℝ) 1) (hv : ∀ i, HasDerivAt (fun r => p r i) (v i) s)
    (hf : ∀ P Q, HasDerivAt (fun r => F r P Q) (F' P Q) s) (P Q : FiniteLaw X) :
    HasDerivAt (fun r => averaged H (p r) (F r) P Q)
      (averaged H (p s) F' P Q+(coins (p s)).expect fun B => ∑ i, if B i then 0 else
        v i/(1-p s i)*twin (shown H B).kernel (shown H B).kernel
          (fun P Q => twin (H i).kernel (H i).kernel (F s) P Q-F s P Q) P Q) s := by
  have h : HasDerivAt (fun r => averaged H (p r) (F r) P Q) _ s :=
    coins_deriv (f := fun r B => twin (shown H B).kernel (shown H B).kernel (F r) P Q)
      (f' := fun B => twin (shown H B).kernel (shown H B).kernel F' P Q) hp hv fun B =>
        HasDerivAt.fun_sum (u := Finset.univ) fun y _ => (hf _ _).const_mul _
  refine h.congr_deriv (congrArg₂ (· + ·) rfl
    (expect_congr _ fun B => Finset.sum_congr rfl fun i _ => ?_))
  cases hB : B i
  · simp only [shown_toggle H hB,twin_sub]
  · simp

end shown
end Twin
end Visibility

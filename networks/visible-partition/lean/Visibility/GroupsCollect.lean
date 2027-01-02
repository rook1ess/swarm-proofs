module
public import Visibility.GroupsEstimate
public import Visibility.GroupsWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Collective sums of the difference of the class posteriors. The thin layer
estimates them, so they are controlled by the relative entropy. -/

set_option linter.unusedSectionVars false

namespace Twin
open Real

theorem expect_cons_family {k : ℕ} {Ω : Type*} [Fintype Ω] (p : Fin (k+1) → FiniteLaw Ω)
    (f : (Fin (k+1) → Ω) → ℝ) :
    (FiniteLaw.pi p).expect f = (FiniteLaw.pi fun i : Fin k => p i.succ).expect fun z =>
      (p 0).expect fun i => f (Fin.cons (α := fun _ => Ω) i z) := by
  let e := Fin.consEquiv (n := k) (fun _ => Ω)
  rw [expect,← e.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [expect,FiniteLaw.pi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
  change (∏ j, (p j).weight (Fin.cons (α := fun _ => Ω) i z j))*f (Fin.cons i z) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

/-- Independent bounded centered terms, not necessarily alike. -/
theorem square_family {k : ℕ} {Ω : Type*} [Fintype Ω] (p : Fin k → FiniteLaw Ω)
    (f : Fin k → Ω → ℝ) {B : ℝ} (hB : 0 < B) (hf : ∀ j x, |f j x| ≤ B)
    (h₀ : ∀ j, (p j).expect (f j) = 0) (hk : 0 < k) :
    (FiniteLaw.pi p).expect (fun z => exp ((∑ j, f j (z j))^2/(4*B^2*k))) ≤ 2 := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h (j : ℕ) (p : Fin j → FiniteLaw Ω) (f : Fin j → Ω → ℝ) (hf : ∀ j x, |f j x| ≤ B)
      (h₀ : ∀ j, (p j).expect (f j) = 0) (hj : j ≤ k) (s : ℝ) :
      (FiniteLaw.pi p).expect (fun z => exp ((s+∑ i, f i (z i))^2/(4*B^2*k))) ≤
      exp (s^2/(4*B^2*k-2*B^2*j)+j*(B^2/(2*B^2*k))) := by
    induction j generalizing s with
    | zero => simp
    | succ j ih =>
      have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      rw [expect_cons_family]
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [swap_expect]
      have hd : 2*B^2 < 4*B^2*k-2*B^2*j := by nlinarith [sq_pos_of_pos hB]
      have he (x : Ω) : (FiniteLaw.pi fun i : Fin j => p i.succ).expect
          (fun z => exp ((s+(f 0 x+∑ i, f i.succ (z i)))^2/(4*B^2*k))) ≤
          exp ((s+f 0 x)^2/(4*B^2*k-2*B^2*j))*exp (j*(B^2/(2*B^2*k))) := by
        rw [← exp_add]
        simpa only [add_assoc] using ih (fun i => p i.succ) (fun i => f i.succ)
          (fun i => hf i.succ) (fun i => h₀ i.succ) (by omega) (s+f 0 x)
      apply ((p 0).expect_mono he).trans
      rw [expect_mul_right]
      apply (mul_le_mul_of_nonneg_right (square_step (p 0) hB (hf 0) (h₀ 0) hd s)
        (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hm : B^2/(4*B^2*k-2*B^2*j) ≤ B^2/(2*B^2*k) := by
        apply div_le_div_of_nonneg_left (sq_nonneg B) (by positivity)
        nlinarith [sq_pos_of_pos hB]
      push_cast
      rw [show 4*B^2*k-2*B^2*((j:ℝ)+1) = 4*B^2*k-2*B^2*j-2*B^2 by ring]
      linarith
  have hh := h k p f hf h₀ le_rfl 0
  simp only [zero_add] at hh
  apply hh.trans
  have hv : (0:ℝ)^2/(4*B^2*k-2*B^2*k)+k*(B^2/(2*B^2*k)) = 1/2 := by field_simp; ring
  rw [hv]
  have h₁ := add_one_le_exp (-(1/2):ℝ)
  have h₂ : exp (-(1/2):ℝ)*exp (1/2) = 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1/2:ℝ)]

section mixed
open Astra.Binary Pin
variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S] {Z : S → Type*}
  [∀ s, Fintype (Z s)] (H : (s : S) → Side X (Z s)) {p : S → ℝ}

/-- The switches are part of the data. -/
def mixed (hp : ∀ s, p s ∈ Set.Ioo (0:ℝ) 1) : Side X (Obs S × ((s : S) → Z s)) where
  kernel x := (coins p).bind fun B => (shown H B).kernel x
  base := (coins p).bind fun B => (shown H B).base
  positive x y := mul_pos (coins_positive hp y.1) ((shown H y.1).positive x y.2)
  full y := mul_pos (coins_positive hp y.1) ((shown H y.1).full y.2)

theorem mixed_output (hp : ∀ s, p s ∈ Set.Ioo (0:ℝ) 1) (P : FiniteLaw X)
    (B : Obs S) (z : (s : S) → Z s) : (P.output (mixed H hp).kernel).weight (B,z) =
      (coins p).weight B*(P.output (shown H B).kernel).weight z := by
  change P.expect (fun x => (coins p).weight B*((shown H B).kernel x).weight z) = _
  rw [expect_mul_left]
  rfl

theorem mixed_twin (hp : ∀ s, p s ∈ Set.Ioo (0:ℝ) 1) (F : Pair X) :
    twin (mixed H hp).kernel (mixed H hp).kernel F = averaged H p F := by
  funext P Q
  rw [twin,expect,Fintype.sum_prod_type,averaged,expect]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [twin,expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc := (coins_positive hp B).ne'
  rw [mixed_output,posterior_scale P hc fun x => rfl,posterior_scale Q hc fun x => rfl,mul_assoc]

/-- The relative entropy of the marks, averaged over the switches. -/
def averagedCost (p : S → ℝ) : Pair X := fun P Q =>
  (coins p).expect fun B => cost (shown H B).kernel (shown H B).kernel P Q

theorem mixed_cost (hp : ∀ s, p s ∈ Set.Ioo (0:ℝ) 1) (P Q : FiniteLaw X) :
    cost (mixed H hp).kernel (mixed H hp).kernel P Q = averagedCost H p P Q := by
  rw [cost,KL,expect,Fintype.sum_prod_type,averagedCost,expect]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [cost,KL,expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc := (coins_positive hp B).ne'
  rw [mixed_output,mixed_output,mul_div_mul_left _ _ hc,mul_assoc]

end mixed
end Twin

namespace Split
open SBM MarkFlow Twin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (π : Grouping L C) {n : ℕ} {r z : ℝ}

/-- The estimate of the class of a vertex from its noisy copy. -/
def decode (r : ℝ) (c : C) (b : Bool) (y : C) : ℝ :=
  if b then ((if y = c then 1 else 0)/scale C-1)/r else 0

theorem decode_mean (hr : r ∈ Set.Ioo (0:ℝ) 1) (j : Fin n) (c : C) (x : Labels n L) :
    ((coin (1*r)).bind fun b => if b then (pin π j).kernel x else (pin π j).base).expect
      (fun y => decode r c y.1 y.2) = inClass π j c x := by
  have hs := (scale_pos C).ne'
  have hr₀ := hr.1.ne'
  have hc : clip (1*r) = r := by rw [one_mul]; exact clip_eq hr.1.le hr.2.le
  rw [expect_bind]
  have h : ((pin π j).kernel x).expect (fun y => ((if y = c then (1:ℝ) else 0)/scale C-1)/r) =
      inClass π j c x/r := by
    rw [expect_div,expect_sub,expect_const,expect_div]
    congr 1
    have e : ((pin π j).kernel x).expect (fun y => if y = c then (1:ℝ) else 0) =
        scale C*(1+inClass π j c x) := by
      rw [← pin_weight]
      simp [expect]
    rw [e]
    field_simp
    ring
  simp only [expect,Fintype.sum_bool,coin,↓reduceIte,Bool.false_eq_true,hc]
  change r*((pin π j).kernel x).expect (fun y => decode r c true y)+
    (1-r)*((pin π j).base).expect (fun y => decode r c false y) = _
  simp only [decode,↓reduceIte,Bool.false_eq_true,expect_const,mul_zero,add_zero]
  rw [h]
  field_simp

theorem decode_bound (hr : r ∈ Set.Ioo (0:ℝ) 1) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (c y : C)
    (b : Bool) : |a-decode r c b y| ≤ 2/(scale C*r) := by
  have hs := scale_pos C
  have hs₁ : scale C ≤ 1 := by
    have := scale_total (C := C)
    have hq : (0:ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
    nlinarith
  have hp : 0 < scale C*r := mul_pos hs hr.1
  have hp₁ : scale C*r ≤ 1 := (mul_le_mul hs₁ hr.2.le hr.1.le zero_le_one).trans_eq (one_mul 1)
  have h₁ : 1 ≤ 1/(scale C*r) := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : |decode r c b y| ≤ 1/(scale C*r) := by
    unfold decode
    split
    · rw [abs_div,abs_of_pos hr.1,show 1/(scale C*r) = (1/scale C)/r by field_simp]
      apply div_le_div_of_nonneg_right _ hr.1.le
      have h₃ : 1 ≤ 1/scale C := (le_div_iff₀ hs).mpr (by linarith)
      split
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [zero_div,zero_sub,abs_neg,abs_one]
        exact h₃
    · rw [abs_zero]
      positivity
  have h₃ : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1],ha.2⟩
  apply (abs_sub _ _).trans
  have : 2/(scale C*r) = 1/(scale C*r)+1/(scale C*r) := by ring
  linarith

section collect
variable {I : Type*} [DecidableEq I] (κ : Fin n → I) (l : I) (c : C)

/-- The number of vertices of one group that lie in class `c`. -/
def count (x : Labels n L) : ℝ := ∑ j, if κ j = l then inClass π j c x else 0

def guess (r : ℝ) (y : Obs (Fin n) × (Fin n → C)) : ℝ :=
  ∑ j, if κ j = l then decode r c (y.1 j) (y.2 j) else 0

theorem guess_moment [NeZero n] (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : Labels n L) :
    ((mixed (fun j : Fin n => pin π j) (p := fun _ => r) fun _ => hr).kernel x).expect
      (fun y => Real.exp ((scale C*r)^2/(16*n)*(count π κ l c x-guess κ l c r y)^2)) ≤ 2 := by
  have hs := scale_pos C
  have hr₀ := hr.1
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let slot := fun j : Fin n => (coin (1*r)).bind fun b =>
    if b then (pin π j).kernel x else (pin π j).base
  let f := fun (j : Fin n) (y : Bool × C) =>
    if κ j = l then inClass π j c x-decode r c y.1 y.2 else 0
  have h := square_family slot f (B := 2/(scale C*r)) (by positivity) (fun j y => by
    simp only [f]
    split
    · exact decode_bound hr _ (inClass_mem π j c x) _ _ _
    · rw [abs_zero]; positivity) (fun j => by
    simp only [f]
    split
    · rw [expect_sub,expect_const,decode_mean π hr,sub_self]
    · exact expect_const _ _) (Nat.pos_of_ne_zero (NeZero.ne n))
  refine le_trans (le_of_eq ?_) h
  let e : (Fin n → Bool × C) ≃ (Fin n → Bool) × (Fin n → C) :=
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => C)
  rw [expect,expect,← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hw : ((mixed (fun j : Fin n => pin π j) (p := fun _ => r) fun _ => hr).kernel x).weight
      (e y) = (FiniteLaw.pi slot).weight y := by
    change (∏ j, (coin (1*r)).weight (y j).1)*(∏ j, (if (y j).1 then (pin π j).kernel x
      else (pin π j).base).weight (y j).2) = ∏ j, (slot j).weight (y j)
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hw]
  congr 2
  have hg : count π κ l c x-guess κ l c r (e y) = ∑ j, f j (y j) := by
    rw [count,guess,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _-(if κ j = l then decode r c (y j).1 (y j).2 else 0) = _
    simp only [f]
    split <;> simp
  rw [hg]
  field_simp
  ring

/-- One collective sum, for one thickness. -/
theorem collect_bound [NeZero n] (hr : r ∈ Set.Ioo (0:ℝ) 1) (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun P Q => group κ (coarse π P) (coarse π Q) l c^2) P Q ≤
      32*n/(scale C*r)^2*(averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q+4) := by
  have hs := scale_pos C
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hr₀ := hr.1
  let W := mixed (fun j : Fin n => pin π j) (p := fun _ => r) fun _ => hr
  have h := estimator_gap W W P Q (count π κ l c) (count π κ l c) (guess κ l c r)
    (r := (scale C*r)^2/(16*n)) (A := 2) (by positivity)
    (fun x => guess_moment π κ l c hr x) (fun x => guess_moment π κ l c hr x)
  rw [mixed_twin,mixed_cost] at h
  have he (P Q : FiniteLaw (Labels n L)) : P.expect (count π κ l c)-Q.expect (count π κ l c) =
      group κ (coarse π P) (coarse π Q) l c := by
    have h (P : FiniteLaw (Labels n L)) : P.expect (count π κ l c) =
        ∑ j, if κ j = l then (coarse π P j).val c else 0 := by
      unfold count
      rw [expect_fintype_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rfl
      · exact expect_const _ _
    rw [h,h,group,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  simp only [he] at h
  apply h.trans_eq
  field_simp
  ring

end collect
end Split
end Visibility

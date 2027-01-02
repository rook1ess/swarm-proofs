module
public import Visibility.GroupsContrast

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! After a handful of marks the information of one more mark dominates the
squared distance of the two messages, on average and with a constant that only
depends on a fixed coarser family of marks. -/

set_option linter.unusedSectionVars false

namespace Marks
open Real Split Leaf
variable {C Z I : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z] [Fintype I]
  (N : SBM C) {d b τ : ℝ}

/-- The relative entropy of one more mark, per unit of strength. -/
def markRef (ν : FiniteLaw Z) (w : Z → Msg C) (u v : Msg C) : ℝ :=
  ν.expect fun z => edgeKL N u v (w z)

/-- The likelihood vector of a message after the marks are removed. -/
def damp (ν : FiniteLaw Z) (w : Z → Msg C) (τ : ℝ) (u : Msg C) (c : C) : ℝ :=
  u.val c*exp (-(τ*strength N ν w c))

variable {N} {ν : FiniteLaw Z} {w : Z → Msg C}

theorem markRef_nonneg (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (u v : Msg C) :
    0 ≤ markRef N ν w u v :=
  expect_nonneg _ fun z => Walk.KL_nonneg (hd.trans_le (link_mem hw u (w z)).1)
    (hd.trans_le (link_mem hw v (w z)).1)

/-- The chance of a list of marks. -/
theorem shown_weight (K : Finset ℕ) (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (u : Msg C) (k : K)
    (z : Fin k → Z) : (handful N w K hν hτ).weight (some ⟨k,z⟩) u =
      τ^(k:ℕ)/(k:ℕ).factorial*(∏ i, ν.weight (z i))*contrast N w (damp N ν w τ u) k z := by
  unfold contrast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change exp (-(τ*strength N ν w c))*(τ^(k:ℕ)/(k:ℕ).factorial)*
    (∏ i, ν.weight (z i)*N.field c (w (z i)))*u.val c = _
  rw [Finset.prod_mul_distrib]
  unfold damp
  ring

/-- The strength of one more mark after a list of marks. -/
theorem shown_link (K : Finset ℕ) (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (u : Msg C) (k : K)
    (z : Fin k → Z) (y : Z) (hp : 0 < contrast N w (damp N ν w τ u) k z) :
    N.link ((handful N w K hν hτ).posterior (some ⟨k,z⟩) u) (w y) =
      contrast N w (damp N ν w τ u) (k+1) (Fin.cons (α := fun _ => Z) y z)/
        contrast N w (damp N ν w τ u) k z := by
  let H := handful N w K hν hτ
  have hq : 0 < τ^(k:ℕ)/((k:ℕ).factorial:ℝ)*(∏ i, ν.weight (z i)) :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => hν _)
  have hW := shown_weight (N := N) (w := w) K hν hτ u k z
  rw [eq_div_iff hp.ne',contrast_cons]
  apply mul_left_cancel₀ hq.ne'
  have e : τ^(k:ℕ)/((k:ℕ).factorial:ℝ)*(∏ i, ν.weight (z i))*
      (N.link (H.posterior (some ⟨k,z⟩) u) (w y)*contrast N w (damp N ν w τ u) k z) =
      H.weight (some ⟨k,z⟩) u*N.link (H.posterior (some ⟨k,z⟩) u) (w y) := by
    rw [hW]
    ring
  rw [e]
  unfold SBM.link contrast
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc,H.bayes]
  change exp (-(τ*strength N ν w c))*(τ^(k:ℕ)/(k:ℕ).factorial)*
    (∏ i, ν.weight (z i)*N.field c (w (z i)))*u.val c*N.field c (w y) = _
  rw [Finset.prod_mul_distrib]
  unfold damp
  ring

section bounds
variable (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hτ : 0 < τ)

include hd hw

theorem fields_mem (k : ℕ) (z : Fin k → Z) (c : C) :
    ∏ i, N.field c (w (z i)) ∈ Set.Icc (d^k) (b^k) := by
  constructor
  · have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k))) (fun _ _ => hd.le)
      fun i _ => (field_mem hw c (w (z i))).1
    simpa using this
  · have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => hd.le.trans (field_mem hw c (w (z i))).1)
      fun i _ => (field_mem hw c (w (z i))).2
    simpa using this

include hτ

theorem damp_mem (u : Msg C) (c : C) : damp N ν w τ u c ∈
    Set.Icc (exp (-(τ*b))*u.val c) (u.val c) := by
  have hs := strength_mem (ν := ν) (w := w) hw c
  have hu := u.property.1 c
  unfold damp
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left hs.2 hτ.le))) hu
  · refine mul_le_of_le_one_right hu (exp_le_one_iff.mpr ?_)
    have := mul_nonneg hτ.le (hd.le.trans hs.1)
    linarith

theorem damped_contrast (u : Msg C) (k : ℕ) (z : Fin k → Z) :
    contrast N w (damp N ν w τ u) k z ∈ Set.Icc (exp (-(τ*b))*d^k) (b^k) := by
  have hf := fields_mem (w := w) hd hw k z
  have hu := damp_mem (ν := ν) (w := w) hd hw hτ u
  have hb : 0 ≤ d^k := by positivity
  constructor
  · have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      mul_le_mul (hu c).1 (hf c).1 hb ((mul_nonneg (exp_pos _).le (u.property.1 c)).trans (hu c).1)
    rw [← Finset.sum_mul,← Finset.mul_sum,u.property.2,mul_one] at h
    exact h
  · have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      mul_le_mul (hu c).2 (hf c).2 (hb.trans (hf c).1) (u.property.1 c)
    rw [← Finset.sum_mul,u.property.2,one_mul] at h
    exact h

end bounds

/-- The mean squared difference of the strengths of one more mark after `k` marks. -/
def excess (N : SBM C) (ν : FiniteLaw Z) (w : Z → Msg C) (τ : ℝ) (u v : Msg C) (k : ℕ) : ℝ :=
  (FiniteLaw.pi fun _ : Fin k => ν).expect fun z => ν.expect fun y =>
    (contrast N w (damp N ν w τ u) (k+1) (Fin.cons (α := fun _ => Z) y z)/
        contrast N w (damp N ν w τ u) k z-
      contrast N w (damp N ν w τ v) (k+1) (Fin.cons (α := fun _ => Z) y z)/
        contrast N w (damp N ν w τ v) k z)^2

/-- The share of the information that belongs to `k` marks. -/
def share (d b τ : ℝ) (k : ℕ) : ℝ := τ^k/k.factorial*(exp (-(τ*b))*d^k)/(6*b)

theorem excess_le (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (K : Finset ℕ)
    (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (u v : Msg C) {k : ℕ} (hk : k ∈ K) :
    share d b τ k*excess N ν w τ u v k ≤ seen (handful N w K hν hτ) (markRef N ν w) u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  let H := handful N w K hν hτ
  let j : K := ⟨k,hk⟩
  have hn (y : Shown K Z) : 0 ≤ H.weight y u*markRef N ν w (H.posterior y u) (H.posterior y v) :=
    mul_nonneg (H.weight_pos _ _).le (markRef_nonneg hd hw _ _)
  have h₁ : ∑ z : Fin k → Z, H.weight (some ⟨j,z⟩) u*
      markRef N ν w (H.posterior (some ⟨j,z⟩) u) (H.posterior (some ⟨j,z⟩) v) ≤
      seen H (markRef N ν w) u v := by
    unfold seen
    rw [Fintype.sum_option,Fintype.sum_sigma]
    refine le_trans ?_ (le_add_of_nonneg_left (hn none))
    exact Finset.single_le_sum (f := fun i : K => ∑ z : Fin i → Z, H.weight (some ⟨i,z⟩) u*
      markRef N ν w (H.posterior (some ⟨i,z⟩) u) (H.posterior (some ⟨i,z⟩) v))
      (fun i _ => Finset.sum_nonneg fun z _ => hn _) (Finset.mem_univ j)
  refine le_trans ?_ h₁
  unfold excess
  rw [← expect_mul_left]
  refine Finset.sum_le_sum fun z _ => ?_
  have cu := damped_contrast (ν := ν) (w := w) hd hw hτ u k z
  have cv := damped_contrast (ν := ν) (w := w) hd hw hτ v k z
  have pu : 0 < contrast N w (damp N ν w τ u) k z := (by positivity : 0 < exp (-(τ*b))*d^k).trans_le cu.1
  have pv : 0 < contrast N w (damp N ν w τ v) k z := (by positivity : 0 < exp (-(τ*b))*d^k).trans_le cv.1
  have hm : ν.expect (fun y => (contrast N w (damp N ν w τ u) (k+1) (Fin.cons (α := fun _ => Z) y z)/
        contrast N w (damp N ν w τ u) k z-
      contrast N w (damp N ν w τ v) (k+1) (Fin.cons (α := fun _ => Z) y z)/
        contrast N w (damp N ν w τ v) k z)^2) ≤
      6*b*markRef N ν w (H.posterior (some ⟨j,z⟩) u) (H.posterior (some ⟨j,z⟩) v) := by
    unfold markRef
    rw [← expect_mul_left]
    refine expect_mono _ fun y => ?_
    have lu := link_mem hw (H.posterior (some ⟨j,z⟩) u) (w y)
    have lv := link_mem hw (H.posterior (some ⟨j,z⟩) v) (w y)
    have h₂ := Walk.KL_quadratic (hd.trans_le lu.1) (hd.trans_le lv.1) lu.2 lv.2
    have e₁ : N.link (H.posterior (some ⟨j,z⟩) u) (w y) = _ :=
      shown_link (N := N) (w := w) K hν hτ u j z y pu
    have e₂ : N.link (H.posterior (some ⟨j,z⟩) v) (w y) = _ :=
      shown_link (N := N) (w := w) K hν hτ v j z y pv
    have h₃ := h₂
    rw [e₁,e₂] at h₃
    refine h₃.trans (le_of_eq ?_)
    unfold edgeKL
    rw [e₁,e₂]
  have hW : H.weight (some ⟨j,z⟩) u = τ^k/k.factorial*(∏ i, ν.weight (z i))*
      contrast N w (damp N ν w τ u) k z := shown_weight (N := N) (w := w) K hν hτ u j z
  rw [hW]
  have hr := markRef_nonneg (ν := ν) (w := w) hd hw (H.posterior (some ⟨j,z⟩) u)
    (H.posterior (some ⟨j,z⟩) v)
  have hq : 0 ≤ ∏ i, ν.weight (z i) := Finset.prod_nonneg fun i _ => ν.nonneg _
  change (∏ i, ν.weight (z i))*(share d b τ k*_) ≤ _
  have h₄ := mul_le_mul_of_nonneg_left hm (show 0 ≤ share d b τ k by unfold share; positivity)
  have h₅ : share d b τ k*(6*b*markRef N ν w (H.posterior (some ⟨j,z⟩) u)
      (H.posterior (some ⟨j,z⟩) v)) = τ^k/k.factorial*(exp (-(τ*b))*d^k)*
        markRef N ν w (H.posterior (some ⟨j,z⟩) u) (H.posterior (some ⟨j,z⟩) v) := by
    unfold share
    field_simp
  rw [h₅] at h₄
  have h₆ := mul_le_mul_of_nonneg_left h₄ hq
  refine h₆.trans ?_
  have h₇ := mul_le_mul_of_nonneg_right cu.1 hr
  have h₈ := mul_le_mul_of_nonneg_left h₇
    (show 0 ≤ τ^k/k.factorial*(∏ i, ν.weight (z i)) by positivity)
  refine le_trans (le_of_eq ?_) (h₈.trans (le_of_eq ?_)) <;> ring

/-- One more mark. -/
theorem energy_step (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hτ : 0 < τ)
    (u v : Msg C) (r : ℝ) (k : ℕ) :
    energy N ν w (fun c => damp N ν w τ u c-r*damp N ν w τ v c) (k+1) ≤
      2*b^2*energy N ν w (fun c => damp N ν w τ u c-r*damp N ν w τ v c) k+
        2*(b^k)^2*excess N ν w τ u v k := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  rw [energy_succ]
  unfold energy excess
  rw [← expect_mul_left,← expect_mul_left,← expect_add]
  refine expect_mono _ fun z => ?_
  rw [← expect_mul_left,← expect_const ν (2*b^2*_),← expect_add]
  refine expect_mono _ fun y => ?_
  rw [contrast_sub,contrast_sub]
  have cu := damped_contrast (ν := ν) (w := w) hd hw hτ u k z
  have cv := damped_contrast (ν := ν) (w := w) hd hw hτ v k z
  have pu : 0 < contrast N w (damp N ν w τ u) k z := (by positivity : 0 < exp (-(τ*b))*d^k).trans_le cu.1
  have pv : 0 < contrast N w (damp N ν w τ v) k z := (by positivity : 0 < exp (-(τ*b))*d^k).trans_le cv.1
  have hv : contrast N w (damp N ν w τ v) (k+1) (Fin.cons (α := fun _ => Z) y z) ∈
      Set.Icc 0 (b*contrast N w (damp N ν w τ v) k z) := by
    rw [contrast_cons]
    have hf := fields_mem (w := w) hd hw k z
    have hp (c : C) : 0 ≤ damp N ν w τ v c*∏ i, N.field c (w (z i)) :=
      mul_nonneg (mul_nonneg (v.property.1 c) (exp_pos _).le)
        ((by positivity : 0 ≤ d^k).trans (hf c).1)
    unfold contrast
    constructor
    · refine Finset.sum_nonneg fun c _ => ?_
      have := mul_nonneg (hp c) (hd.le.trans (field_mem hw c (w y)).1)
      exact this.trans_eq (by ring)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have := mul_le_mul_of_nonneg_left (field_mem hw c (w y)).2 (hp c)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  generalize contrast N w (damp N ν w τ u) (k+1) (Fin.cons (α := fun _ => Z) y z) = A'
  generalize contrast N w (damp N ν w τ v) (k+1) (Fin.cons (α := fun _ => Z) y z) = B' at hv
  generalize contrast N w (damp N ν w τ u) k z = A at cu pu
  generalize contrast N w (damp N ν w τ v) k z = B at cv pv hv
  have e : A'-r*B' = B'/B*(A-r*B)+A*(A'/A-B'/B) := by
    field_simp
    ring
  rw [e]
  have h₁ : (B'/B)^2 ≤ b^2 := by
    refine pow_le_pow_left₀ (div_nonneg hv.1 pv.le) ?_ 2
    rw [div_le_iff₀ pv]
    exact hv.2
  have h₂ : A^2 ≤ (b^k)^2 := pow_le_pow_left₀ pu.le cu.2 2
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (A-r*B))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (A'/A-B'/B))
  nlinarith [sq_nonneg (B'/B*(A-r*B)-A*(A'/A-B'/B))]

/-- The constant for the contrasts of `k` marks. -/
def storeCap (d b τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*b^2*storeCap d b τ k+2*(b^k)^2/share d b τ k

theorem storeCap_nonneg (hd : 0 < d) (hb : 0 < b) (hτ : 0 < τ) (k : ℕ) : 0 ≤ storeCap d b τ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have : 0 < share d b τ k := by unfold share; positivity
    unfold storeCap
    positivity

theorem energy_bound (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (K : Finset ℕ)
    (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (u v : Msg C) {r : ℝ}
    (hr : ∑ c, damp N ν w τ u c = r*∑ c, damp N ν w τ v c) (k : ℕ) (hk : ∀ j < k, j ∈ K) :
    energy N ν w (fun c => damp N ν w τ u c-r*damp N ν w τ v c) k ≤
      storeCap d b τ k*seen (handful N w K hν hτ) (markRef N ν w) u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  induction k with
  | zero =>
    unfold energy contrast storeCap
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hr,sub_self]
    simp
  | succ k ih =>
    have h₁ := ih fun j hj => hk j (by omega)
    have h₂ := excess_le (w := w) hd hw K hν hτ u v (hk k (by omega))
    have hs : 0 < share d b τ k := by unfold share; positivity
    have h₃ : excess N ν w τ u v k ≤
        seen (handful N w K hν hτ) (markRef N ν w) u v/share d b τ k := by
      rw [le_div_iff₀ hs,mul_comm]
      exact h₂
    refine (energy_step hd hw hτ u v r k).trans ?_
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*b^2 by positivity)
    have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*(b^k)^2 by positivity)
    refine (add_le_add h₄ h₅).trans_eq ?_
    change _ = (2*b^2*storeCap d b τ k+2*(b^k)^2/share d b τ k)*_
    field_simp

/-- The distance of two messages from the contrast of their likelihood vectors. -/
theorem gap_contrast (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hτ : 0 < τ)
    (u v : Msg C) (r : ℝ) : gapSq u v ≤ 2*exp (τ*b)^2*(1+Fintype.card C)*
      ∑ c, (damp N ν w τ u c-r*damp N ν w τ v c)^2 := by
  let η := fun c => damp N ν w τ u c-r*damp N ν w τ v c
  let e := fun c => exp (τ*strength N ν w c)
  let X := exp (τ*b)
  have he (c) : e c^2 ≤ X^2 := by
    have hs := strength_mem (ν := ν) (w := w) hw c
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 hτ.le)) 2
  have h₁ (c) : e c*η c = u.val c-r*v.val c := by
    simp only [e,η,damp]
    have : exp (τ*strength N ν w c)*exp (-(τ*strength N ν w c)) = 1 := by
      rw [← exp_add,add_neg_cancel,exp_zero]
    linear_combination (u.val c-r*v.val c)*this
  have h₂ : 1-r = ∑ c, e c*η c := by
    simp only [h₁,Finset.sum_sub_distrib,← Finset.mul_sum,u.property.2,v.property.2,mul_one]
  have h₃ : (1-r)^2 ≤ Fintype.card C*X^2*∑ c, η c^2 := by
    rw [h₂]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => sq_nonneg _)
    refine (Finset.sum_le_sum fun c _ => he c).trans_eq ?_
    simp
  have h₄ (c) : (u.val c-v.val c)^2 ≤ 2*(X^2*η c^2)+2*(1-r)^2*v.val c := by
    have e₁ : u.val c-v.val c = e c*η c+(r-1)*v.val c := by rw [h₁]; ring
    have p₀ := v.property.1 c
    have p₁ : v.val c ≤ 1 := (Finset.single_le_sum (fun e _ => v.property.1 e)
      (Finset.mem_univ c)).trans_eq v.property.2
    have p₂ : v.val c^2 ≤ v.val c := by nlinarith
    have p₃ := mul_le_mul_of_nonneg_right (he c) (sq_nonneg (η c))
    have p₄ := mul_le_mul_of_nonneg_left p₂ (sq_nonneg (1-r))
    rw [e₁]
    nlinarith [sq_nonneg (e c*η c-(r-1)*v.val c)]
  have h₅ := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h₄ c
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    v.property.2,mul_one] at h₅
  refine h₅.trans ?_
  change _ ≤ 2*X^2*(1+Fintype.card C)*∑ c, η c^2
  linarith

/-- After the stored marks, one more mark carries on average a fixed share of the
squared distance. The constant only depends on a coarser family of marks. -/
theorem store_lower (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hτ : 0 < τ)
    {μ : FiniteLaw I} {w' : I → Msg C} (hμ : ∀ i, 0 < μ.weight i)
    (hs : ∀ c e : C, c ≠ e → ∃ i, N.field c (w' i) ≠ N.field e (w' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Z : Type} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg C) (g : Z → I)
      (hν : ∀ z, 0 < ν.weight z), (∀ i c, ∑ z, ν.weight z*(w z).val c*(open scoped Classical in
        if g z = i then 1 else 0) = μ.weight i*(w' i).val c) →
      ∀ K : Finset ℕ, (∀ j < Fintype.card C, j ∈ K) → ∀ u v : Msg C,
        c₀*gapSq u v ≤ seen (handful N w K hν hτ) (markRef N ν w) u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  obtain ⟨r,hr,hlow⟩ := contrast_lower hμ hs
  let A := ∑ k ∈ Finset.range (Fintype.card C+1), storeCap d b τ k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => storeCap_nonneg hd hb hτ k
  let B := 2*exp (τ*b)^2*(1+Fintype.card C)
  have hB : 0 < B := by positivity
  refine ⟨r/((A+1)*B),by positivity,?_⟩
  intro Z _ ν w g hν hg K hK u v
  let S := seen (handful N w K hν hτ) (markRef N ν w) u v
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ =>
    mul_nonneg ((handful N w K hν hτ).weight_pos _ _).le (markRef_nonneg hd hw _ _)
  have pv : 0 < ∑ c, damp N ν w τ v c := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      (damp_mem (ν := ν) (w := w) hd hw hτ v c).1
    rw [← Finset.mul_sum,v.property.2,mul_one] at h
    exact (exp_pos _).trans_le h
  let ρ := (∑ c, damp N ν w τ u c)/∑ c, damp N ν w τ v c
  have hρ : ∑ c, damp N ν w τ u c = ρ*∑ c, damp N ν w τ v c := (div_mul_cancel₀ _ pv.ne').symm
  let η := fun c => damp N ν w τ u c-ρ*damp N ν w τ v c
  have h₁ : ∑ k ∈ Finset.range (Fintype.card C+1), energy N μ w' η k ≤ A*S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => (energy_coarse g hg η k).trans ?_
    have hk' := Finset.mem_range.mp hk
    exact energy_bound hd hw K hν hτ u v hρ k fun j hj => hK j (by omega)
  have h₂ := (hlow η).trans h₁
  have h₃ := gap_contrast (ν := ν) (w := w) hw hτ u v ρ
  have h₄ : gapSq u v ≤ B*(A*S/r) := by
    refine h₃.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    rw [le_div_iff₀ hr,mul_comm]
    exact h₂
  have h₅ : r/((A+1)*B)*gapSq u v ≤ r/((A+1)*B)*(B*(A*S/r)) :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  refine h₅.trans ?_
  have e : r/((A+1)*B)*(B*(A*S/r)) = A/(A+1)*S := by field_simp
  rw [e]
  exact mul_le_of_le_one_left hS ((div_le_one (by positivity)).mpr (by linarith))

/-- The same share on average after the marks. -/
theorem store_share (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hτ : 0 < τ)
    {μ : FiniteLaw I} {w' : I → Msg C} (hμ : ∀ i, 0 < μ.weight i)
    (hs : ∀ c e : C, c ≠ e → ∃ i, N.field c (w' i) ≠ N.field e (w' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Z : Type} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg C) (g : Z → I)
      (hν : ∀ z, 0 < ν.weight z), (∀ i c, ∑ z, ν.weight z*(w z).val c*(open scoped Classical in
        if g z = i then 1 else 0) = μ.weight i*(w' i).val c) →
      ∀ K : Finset ℕ, (∀ j < Fintype.card C, j ∈ K) → ∀ u v : Msg C,
        c₀*seen (handful N w K hν hτ) gapSq u v ≤
          seen (handful N w K hν hτ) (markRef N ν w) u v := by
  obtain ⟨c₀,hc,h⟩ := store_lower hd hw hτ hμ hs
  have hp : 0 < spreadCap C d b τ := spreadCap_pos
  refine ⟨c₀/spreadCap C d b τ,div_pos hc hp,?_⟩
  intro Z _ ν w g hν hg K hK u v
  refine le_trans ?_ (h ν w g hν hg K hK u v)
  have h₁ := mul_le_mul_of_nonneg_left (spread (w := w) hd hw K hν hτ u v)
    (div_pos hc hp).le
  refine h₁.trans_eq ?_
  field_simp

end Marks
end Visibility

module
public import Visibility.GroupsStore
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A slot that shows at most one mark, for small strength. Its relative entropy
is almost the information rate of the marks, and the slot itself hardly changes
this rate. The errors are small multiples of the squared distance. -/

set_option linter.unusedSectionVars false

namespace Marks
open Real Split Leaf
variable {C Z : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z]
  {N : SBM C} {d b μ η : ℝ} {ν : FiniteLaw Z} {w : Z → Msg C}

theorem sum_abs_sq (f g : C → ℝ) {K : ℝ} (h : ∀ c, |g c| ≤ K) :
    (∑ c, f c*g c)^2 ≤ Fintype.card C*K^2*∑ c, f c^2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => sq_nonneg _)
  refine (Finset.sum_le_sum fun c _ => sq_le_sq' (neg_le_of_abs_le (h c)) (le_of_abs_le (h c))).trans_eq ?_
  simp

theorem exp_third {x : ℝ} (hx : x ≤ 1) : 1/3 ≤ exp (-x) := by
  have h₁ : exp (-1) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
  have h₂ : 1/3 ≤ exp (-1) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (exp_pos 1) (exp_one_lt_d9.le.trans (by norm_num))
  exact h₂.trans h₁

/-- The damping factor of a label in a slot. -/
theorem damp_factor (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (hμ : 0 < μ) (c : C) :
    1-exp (-(μ*strength N ν w c)) ∈ Set.Icc 0 (μ*b) := by
  have hs := strength_mem (ν := ν) (w := w) hw c
  have h₀ := mul_nonneg hμ.le (hd.le.trans hs.1)
  constructor
  · have : exp (-(μ*strength N ν w c)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  · have h₁ := add_one_le_exp (-(μ*strength N ν w c))
    have h₂ := mul_le_mul_of_nonneg_left hs.2 hμ.le
    linarith

/-- The relative entropy of the slot is at least that of the single marks. -/
theorem slot_marks (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (hν : ∀ z, 0 < ν.weight z) (hμ : 0 < μ) (u v : Msg C) :
    μ*ν.expect (fun z => intensityKL (∑ c, damp N ν w μ u c*N.field c (w z))
      (∑ c, damp N ν w μ v c*N.field c (w z))) ≤
      Pin.KL ((handful N w {1} hν hμ).prob u) ((handful N w {1} hν hμ).prob v) := by
  let H := handful N w {1} hν hμ
  have hp (u : Msg C) (y) : 0 < H.weight y u := H.weight_pos y u
  have h₁ : Pin.KL (H.prob u) (H.prob v) = ∑ y, intensityKL (H.weight y u) (H.weight y v) := by
    have e (y) : intensityKL (H.weight y u) (H.weight y v) =
        H.weight y u*log (H.weight y u/H.weight y v)-H.weight y u+H.weight y v := by
      rw [intensityKL,log_div (hp u y).ne' (hp v y).ne']
    simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,H.total,sub_add_cancel]
    rfl
  let j : ({1} : Finset ℕ) := ⟨1,Finset.mem_singleton_self 1⟩
  have h₂ : ∑ z : Fin 1 → Z, intensityKL (H.weight (some ⟨j,z⟩) u) (H.weight (some ⟨j,z⟩) v) ≤
      ∑ y, intensityKL (H.weight y u) (H.weight y v) := by
    rw [Fintype.sum_option,Fintype.sum_sigma]
    have hn (y) : 0 ≤ intensityKL (H.weight y u) (H.weight y v) := Walk.KL_nonneg (hp u y) (hp v y)
    refine le_trans ?_ (le_add_of_nonneg_left (hn none))
    exact Finset.single_le_sum (f := fun i : ({1} : Finset ℕ) => ∑ z : Fin i → Z,
      intensityKL (H.weight (some ⟨i,z⟩) u) (H.weight (some ⟨i,z⟩) v))
      (fun i _ => Finset.sum_nonneg fun z _ => hn _) (Finset.mem_univ j)
  rw [h₁]
  refine le_trans (le_of_eq ?_) h₂
  have e (u : Msg C) (z : Fin 1 → Z) : H.weight (some ⟨j,z⟩) u =
      μ*ν.weight (z 0)*∑ c, damp N ν w μ u c*N.field c (w (z 0)) := by
    have := shown_weight (N := N) (w := w) {1} hν hμ u j z
    refine this.trans ?_
    change μ^1/((1:ℕ).factorial:ℝ)*(∏ i : Fin 1, ν.weight (z i))*
      (∑ c, damp N ν w μ u c*∏ i : Fin 1, N.field c (w (z i))) = _
    simp
  have pos (u : Msg C) (z : Z) : 0 < ∑ c, damp N ν w μ u c*N.field c (w z) := by
    have := damped_contrast (ν := ν) (w := w) hd hw hμ u 1 fun _ => z
    unfold contrast at this
    simp only [Finset.univ_unique,Finset.prod_const,Finset.card_singleton,pow_one] at this
    exact (by positivity : 0 < exp (-(μ*b))*d).trans_le this.1
  have h₃ (z : Fin 1 → Z) : intensityKL (H.weight (some ⟨j,z⟩) u) (H.weight (some ⟨j,z⟩) v) =
      μ*(ν.weight (z 0)*intensityKL (∑ c, damp N ν w μ u c*N.field c (w (z 0)))
        (∑ c, damp N ν w μ v c*N.field c (w (z 0)))) := by
    rw [e,e,intensityKL_scale (pos u _) (pos v _) (mul_pos hμ (hν _)),mul_assoc]
  simp only [h₃]
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) Z) (fun z => ν.weight z*
    intensityKL (∑ c, damp N ν w μ u c*N.field c (w z))
      (∑ c, damp N ν w μ v c*N.field c (w z)))).symm

/-- The information rate against the relative entropy of the slot. -/
theorem slot_lower (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (hν : ∀ z, 0 < ν.weight z) (hμ : 0 < μ) (hμ₁ : μ*b ≤ 1) (hη : 0 < η) (u v : Msg C) :
    markRef N ν w u v ≤ (1+η)*(1/μ*
      Pin.KL ((handful N w {1} hν hμ).prob u) ((handful N w {1} hν hμ).prob v))+
        (1+1/η)*(3*Fintype.card C*b^4/(2*d))*μ^2*gapSq u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  have hm := slot_marks (w := w) hd hw hν hμ u v
  have h (z : Z) : edgeKL N u v (w z) ≤ (1+η)*intensityKL
      (∑ c, damp N ν w μ u c*N.field c (w z)) (∑ c, damp N ν w μ v c*N.field c (w z))+
      (1+1/η)*(3*Fintype.card C*b^4/(2*d))*μ^2*gapSq u v := by
    have low (u : Msg C) : d/3 ≤ ∑ c, damp N ν w μ u c*N.field c (w z) := by
      have := damped_contrast (ν := ν) (w := w) hd hw hμ u 1 fun _ => z
      unfold contrast at this
      simp only [Finset.univ_unique,Finset.prod_const,Finset.card_singleton,pow_one] at this
      have h₂ := mul_le_mul_of_nonneg_right (exp_third hμ₁) hd.le
      linarith [this.1]
    have up (u : Msg C) : (1-0)*(∑ c, damp N ν w μ u c*N.field c (w z)) ≤ N.link u (w z) := by
      rw [sub_zero,one_mul]
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
        (damp_mem (ν := ν) (w := w) hd hw hμ u c).2 (hd.le.trans (field_mem hw c (w z)).1)
    have h₁ := kl_compare (d := d/3) (ε := 0) (by positivity) (low u) (low v) ⟨le_rfl,zero_lt_one⟩
      hη (up u) (up v)
    rw [sub_zero,div_one,one_mul] at h₁
    refine h₁.trans (add_le_add le_rfl ?_)
    have e : N.link u (w z)-N.link v (w z)-((∑ c, damp N ν w μ u c*N.field c (w z))-
        ∑ c, damp N ν w μ v c*N.field c (w z)) = ∑ c, (u.val c-v.val c)*
          ((1-exp (-(μ*strength N ν w c)))*N.field c (w z)) := by
      unfold SBM.link damp
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e]
    have h₂ := sum_abs_sq (fun c => u.val c-v.val c)
      (fun c => (1-exp (-(μ*strength N ν w c)))*N.field c (w z)) (K := μ*b*b)
      fun c => by
        have f₁ := damp_factor (ν := ν) (w := w) hd hw hμ c
        have f₂ := field_mem hw c (w z)
        rw [abs_of_nonneg (mul_nonneg f₁.1 (hd.le.trans f₂.1))]
        exact mul_le_mul f₁.2 f₂.2 (hd.le.trans f₂.1) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (1+1/η)/(2*(d/3)) by positivity)
    refine h₃.trans (le_of_eq ?_)
    change _*(_*gapSq u v) = _
    field_simp
  have h₁ := ν.expect_mono h
  rw [expect_add,expect_mul_left,expect_const] at h₁
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hμ,mul_comm]
  exact hm

theorem markRef_upper (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (u v : Msg C) :
    markRef N ν w u v ≤ b^2*Fintype.card C/d*gapSq u v := by
  refine (ν.expect_mono fun z => ?_).trans_eq (ν.expect_const _)
  have l₁ := link_mem hw u (w z)
  have l₂ := link_mem hw v (w z)
  refine (Walk.KL_upper (hd.trans_le l₁.1) (hd.trans_le l₂.1)).trans ?_
  have := div_le_div₀ (by have := gapSq_nonneg u v; positivity) (link_sq hd hw u v (w z)) hd l₂.1
  exact this.trans_eq (by ring)

/-- What is left after the slot has shown a mark. -/
theorem slot_shown (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (hν : ∀ z, 0 < ν.weight z) (hμ : 0 < μ) (hμ₁ : μ*b ≤ 1) (u v : Msg C)
    (k : ({1} : Finset ℕ)) : ∑ z : Fin k → Z, (handful N w {1} hν hμ).weight (some ⟨k,z⟩) u*
      markRef N ν w ((handful N w {1} hν hμ).posterior (some ⟨k,z⟩) u)
        ((handful N w {1} hν hμ).posterior (some ⟨k,z⟩) v) ≤
      b^2*Fintype.card C/d*(6*(1+Fintype.card C)*b^2/d)*μ*gapSq u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  obtain ⟨k,hk⟩ := k
  obtain rfl : k = 1 := Finset.mem_singleton.mp hk
  let H := handful N w {1} hν hμ
  let j : ({1} : Finset ℕ) := ⟨1,hk⟩
  have hg := gapSq_nonneg u v
  have h (z : Fin 1 → Z) : H.weight (some ⟨j,z⟩) u*markRef N ν w (H.posterior (some ⟨j,z⟩) u)
      (H.posterior (some ⟨j,z⟩) v) ≤ ν.weight (z 0)*
        (b^2*Fintype.card C/d*(6*(1+Fintype.card C)*b^2/d)*μ*gapSq u v) := by
    have hz := hν (z 0)
    have kern (c : C) : (H.kernel c).weight (some ⟨j,z⟩) =
        exp (-(μ*strength N ν w c))*μ*(ν.weight (z 0)*N.field c (w (z 0))) := by
      change exp (-(μ*strength N ν w c))*(μ^1/((1:ℕ).factorial:ℝ))*
        (∏ i : Fin 1, ν.weight (z i)*N.field c (w (z i))) = _
      simp
    have low (c : C) : 1/3*μ*(ν.weight (z 0)*d) ≤ (H.kernel c).weight (some ⟨j,z⟩) := by
      rw [kern]
      have hs := strength_mem (ν := ν) (w := w) hw c
      have e₁ : 1/3 ≤ exp (-(μ*strength N ν w c)) :=
        exp_third ((mul_le_mul_of_nonneg_left hs.2 hμ.le).trans hμ₁)
      exact mul_le_mul (mul_le_mul_of_nonneg_right e₁ hμ.le)
        (mul_le_mul_of_nonneg_left (field_mem hw c _).1 hz.le) (by positivity) (by positivity)
    have up (c : C) : (H.kernel c).weight (some ⟨j,z⟩) ≤ μ*(ν.weight (z 0)*b) := by
      rw [kern]
      have f₁ := damp_factor (ν := ν) (w := w) hd hw hμ c
      have e₁ : exp (-(μ*strength N ν w c)) ≤ 1 := by linarith [f₁.1]
      have f₂ := field_mem hw c (w (z 0))
      exact mul_le_mul (mul_le_of_le_one_left hμ.le e₁) (mul_le_mul_of_nonneg_left f₂.2 hz.le)
        (mul_nonneg hz.le (hd.le.trans f₂.1)) hμ.le
    have h₁ := gap_posterior H (some ⟨j,z⟩) u v (by positivity) low up
    have h₂ := mul_le_mul_of_nonneg_left (markRef_upper (ν := ν) (w := w) hd hw
      (H.posterior (some ⟨j,z⟩) u) (H.posterior (some ⟨j,z⟩) v)) (H.weight_pos (some ⟨j,z⟩) u).le
    refine h₂.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b^2*Fintype.card C/d by positivity)
    refine le_trans (le_of_eq (by ring)) (h₃.trans (le_of_eq ?_))
    field_simp
    ring
  refine (Finset.sum_le_sum fun z _ => h z).trans_eq ?_
  rw [← Finset.sum_mul]
  have : ∑ z : Fin 1 → Z, ν.weight (z 0) = 1 :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) Z) fun z => ν.weight z).trans ν.total
  exact (congrArg (·*_) this).trans (one_mul _)

/-- What is left after the slot has shown nothing. -/
theorem slot_empty (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (hν : ∀ z, 0 < ν.weight z) (hμ : 0 < μ) (hμ₁ : μ*b ≤ 1/2) (hη : 0 < η) (u v : Msg C) :
    markRef N ν w ((handful N w {1} hν hμ).posterior none u)
        ((handful N w {1} hν hμ).posterior none v) ≤
      (1+2*(μ*b))*((1+η)*markRef N ν w u v+
        (1+1/η)*(18*Fintype.card C*b^4/d)*μ^2*gapSq u v) := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  let H := handful N w {1} hν hμ
  let g := fun c => (H.kernel c).weight none
  have hg (c : C) : g c ∈ Set.Icc (1-μ*b) 1 := by
    have hs := strength_mem (ν := ν) (w := w) hw c
    have h₀ := mul_nonneg hμ.le (hd.le.trans hs.1)
    have e : g c = 1-exp (-(μ*strength N ν w c))*(μ*strength N ν w c) := by
      change 1-∑ k ∈ {1}, pois (μ*strength N ν w c) k = _
      simp [pois]
    have e₁ : exp (-(μ*strength N ν w c)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e₂ := mul_nonneg (exp_pos (-(μ*strength N ν w c))).le h₀
    have e₃ := mul_le_of_le_one_left h₀ e₁
    have e₄ := mul_le_mul_of_nonneg_left hs.2 hμ.le
    rw [e]
    constructor <;> linarith
  have hG (u : Msg C) : H.weight none u ∈ Set.Icc (1-μ*b) 1 := by
    have h₁ := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hg c).1 (u.property.1 c)
    have h₂ := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hg c).2 (u.property.1 c)
    rw [← Finset.mul_sum,u.property.2,mul_one] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hhalf : 1/2 ≤ 1-μ*b := by linarith
  have post (u : Msg C) (c : C) : (H.posterior none u).val c = g c*u.val c/H.weight none u := rfl
  have h (z : Z) : edgeKL N (H.posterior none u) (H.posterior none v) (w z) ≤
      (1+2*(μ*b))*((1+η)*edgeKL N u v (w z)+
        (1+1/η)*(18*Fintype.card C*b^4/d)*μ^2*gapSq u v) := by
    have low (u : Msg C) : (1-μ*b)*N.link u (w z) ≤ N.link (H.posterior none u) (w z) := by
      unfold SBM.link
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [post,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hd.le.trans (field_mem hw c (w z)).1)
      rw [le_div_iff₀ (by linarith [(hG u).1] : 0 < H.weight none u)]
      have h₁ := mul_le_mul_of_nonneg_right (hg c).1 (u.property.1 c)
      have h₂ : 0 ≤ (1-μ*b)*u.val c := mul_nonneg (by linarith) (u.property.1 c)
      exact (mul_le_of_le_one_right h₂ (hG u).2).trans h₁
    have h₁ := kl_compare (ε := μ*b) hd (link_mem hw u (w z)).1 (link_mem hw v (w z)).1
      ⟨by positivity,by linarith⟩ hη (low u) (low v)
    have h₂ : 1/(1-μ*b) ≤ 1+2*(μ*b) := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_pos hμ hb
      nlinarith
    have hk : 0 ≤ intensityKL (N.link u (w z)) (N.link v (w z)) :=
      Walk.KL_nonneg (hd.trans_le (link_mem hw u (w z)).1) (hd.trans_le (link_mem hw v (w z)).1)
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    -- the change of the difference
    let s := ∑ c, |u.val c-v.val c|
    have hs₀ : 0 ≤ s := Finset.sum_nonneg fun c _ => abs_nonneg _
    have hs : s^2 ≤ Fintype.card C*gapSq u v := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset C) (fun _ => (1:ℝ))
        (fun c => |u.val c-v.val c|)
      simpa [sq_abs,s,gapSq] using this
    have hU := hG u
    have hV := hG v
    have pU : 0 < H.weight none u := by linarith [hU.1]
    have pV : 0 < H.weight none v := by linarith [hV.1]
    have hdiff : |H.weight none v-H.weight none u| ≤ μ*b*s := by
      have e : H.weight none v-H.weight none u = ∑ c, (u.val c-v.val c)*(1-g c) := by
        have e₁ : ∑ c, (u.val c-v.val c) = 0 := by
          rw [Finset.sum_sub_distrib,u.property.2,v.property.2,sub_self]
        have e₂ : H.weight none v-H.weight none u = ∑ c, (g c*v.val c-g c*u.val c) := by
          rw [Finset.sum_sub_distrib]
          rfl
        rw [e₂]
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at e₁ ⊢
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        have e₃ : ∑ c, (u.val c-v.val c)*g c = ∑ c, g c*u.val c-∑ c, g c*v.val c := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,e₃]
        linarith
      rw [e,Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [(hg c).1,(hg c).2,mul_pos hμ hb]
    have hcoord (c : C) : |((H.posterior none u).val c-(H.posterior none v).val c)-
        (u.val c-v.val c)| ≤ 2*(μ*b)*|u.val c-v.val c|+4*(μ*b*s)*v.val c := by
      have e : ((H.posterior none u).val c-(H.posterior none v).val c)-(u.val c-v.val c) =
          (u.val c-v.val c)*((g c-H.weight none u)/H.weight none u)+
          v.val c*(g c*(H.weight none v-H.weight none u)/(H.weight none u*H.weight none v)) := by
        rw [post,post]
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_div,abs_of_pos pU,div_le_iff₀ pU]
        have h₃ : |g c-H.weight none u| ≤ μ*b := abs_le.mpr
          ⟨by linarith [(hg c).1,hU.2],by linarith [(hg c).2,hU.1]⟩
        have := mul_le_mul_of_nonneg_left (hhalf.trans hU.1)
          (show 0 ≤ 2*(μ*b) by positivity)
        linarith
      · rw [abs_mul,abs_of_nonneg (v.property.1 c),mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (v.property.1 c)
        rw [abs_div,abs_mul,abs_of_nonneg (by linarith [(hg c).1] : 0 ≤ g c),
          abs_of_pos (mul_pos pU pV),div_le_iff₀ (mul_pos pU pV)]
        have h₃ := mul_le_mul (hg c).2 hdiff (abs_nonneg _) zero_le_one
        have h₄ : 1/4 ≤ H.weight none u*H.weight none v := by
          have := mul_le_mul (hhalf.trans hU.1) (hhalf.trans hV.1) (by norm_num) pU.le
          linarith
        have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*(μ*b*s) by positivity)
        linarith
    have htotal : |(N.link (H.posterior none u) (w z)-N.link (H.posterior none v) (w z))-
        (N.link u (w z)-N.link v (w z))| ≤ 6*(μ*b*s)*b := by
      have e : (N.link (H.posterior none u) (w z)-N.link (H.posterior none v) (w z))-
          (N.link u (w z)-N.link v (w z)) = ∑ c, (((H.posterior none u).val c-
            (H.posterior none v).val c)-(u.val c-v.val c))*N.field c (w z) := by
        unfold SBM.link
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h₃ (c : C) : |(((H.posterior none u).val c-(H.posterior none v).val c)-
          (u.val c-v.val c))*N.field c (w z)| ≤
          (2*(μ*b)*|u.val c-v.val c|+4*(μ*b*s)*v.val c)*b := by
        have f₂ := field_mem hw c (w z)
        rw [abs_mul,abs_of_nonneg (hd.le.trans f₂.1)]
        exact mul_le_mul (hcoord c) f₂.2 (hd.le.trans f₂.1)
          ((abs_nonneg _).trans (hcoord c))
      refine (Finset.sum_le_sum fun c _ => h₃ c).trans_eq ?_
      rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,v.property.2]
      change (2*(μ*b)*s+4*(μ*b*s)*1)*b = _
      ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htotal 2
    rw [sq_abs] at hsq
    have h₃ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1+1/η)/(2*d) by positivity)
    refine h₃.trans ?_
    have h₄ := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (1+1/η)*(18*b^4/d)*μ^2 by positivity)
    refine le_trans (le_of_eq ?_) (h₄.trans (le_of_eq ?_))
    · field_simp
      ring
    · ring
  have h₁ := ν.expect_mono h
  rw [expect_mul_left,expect_add,expect_mul_left,expect_const] at h₁
  exact h₁

end Marks
end Visibility

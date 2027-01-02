module
public import Visibility.GroupsSlot
public import Visibility.GroupsRules

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The two hypotheses of the differential inequality on the marks of the path:
the information rate dominates the distance of the class posteriors, and is paid
by the slot, on average over the common observations. -/

set_option linter.unusedSectionVars false

namespace Marks
open Real Split Leaf
variable {C Z : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z]
  {N : SBM C} {d b : ℝ}

/-- Both comparisons for the slot, with arbitrarily small errors. -/
theorem slot_point (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) {κ a : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) : ∃ μ₁ : ℝ, 0 < μ₁ ∧ ∀ {Z : Type} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg C)
      (hν : ∀ z, 0 < ν.weight z) (μ : ℝ) (hμ : 0 < μ), μ ≤ μ₁ → ∀ u v : Msg C,
      markRef N ν w u v ≤ (1+κ)*(1/μ*Pin.KL ((handful N w {1} hν hμ).prob u)
        ((handful N w {1} hν hμ).prob v))+a*gapSq u v ∧
      seen (handful N w {1} hν hμ) (markRef N ν w) u v ≤ (1+κ)*(1/μ*Pin.KL
        ((handful N w {1} hν hμ).prob u) ((handful N w {1} hν hμ).prob v))+a*gapSq u v := by
  have hb : 0 < b := by
    have := hw (Classical.arbitrary C) (Classical.arbitrary C)
    linarith [this.1,this.2]
  let η := min 1 (κ/8)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη₂ : 8*η ≤ κ := by
    have : η ≤ κ/8 := min_le_right _ _
    linarith
  let K₁ := (1+1/η)*(3*Fintype.card C*b^4/(2*d))
  let K₂ := (1+1/η)*(18*Fintype.card C*b^4/d)
  let K₃ := b^2*Fintype.card C/d*(6*(1+Fintype.card C)*b^2/d)
  have p₁ : 0 ≤ K₁ := by positivity
  have p₂ : 0 ≤ K₂ := by positivity
  have p₃ : 0 ≤ K₃ := by positivity
  let B := 4*K₁+2*K₂+K₃+1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (min (η/(2*b)) (a/B)),by positivity,?_⟩
  intro Z _ ν w hν μ hμ hle u v
  have l₁ : μ ≤ 1 := hle.trans (min_le_left _ _)
  have l₂ : μ*b ≤ η/2 := by
    have h : μ ≤ η/(2*b) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have l₃ : B*μ ≤ a := by
    have h : μ ≤ a/B := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hB] at h
    linarith
  have l₄ : μ^2 ≤ μ := by nlinarith
  let g := gapSq u v
  have hg : 0 ≤ g := gapSq_nonneg u v
  let H := handful N w {1} hν hμ
  let X := 1/μ*Pin.KL (H.prob u) (H.prob v)
  have hX : 0 ≤ X := mul_nonneg (by positivity)
    (Pin.kl_nonneg (fun y => H.weight_pos y u) fun y => H.weight_pos y v)
  have h₁ : markRef N ν w u v ≤ (1+η)*X+K₁*μ^2*g :=
    slot_lower hd hw hν hμ (by linarith) hη u v
  have h₁' : markRef N ν w u v ≤ (1+η)*X+K₁*μ*g := by
    refine h₁.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l₄ p₁) hg
  have e₁ : K₁*μ*g ≤ a*g := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ l₃) hg
    refine mul_le_mul_of_nonneg_right ?_ hμ.le
    simp only [B]
    linarith
  refine ⟨h₁'.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hX) e₁),?_⟩
  have hr : 0 ≤ markRef N ν w (H.posterior none u) (H.posterior none v) := markRef_nonneg hd hw _ _
  have hnone : H.weight none u ≤ 1 := by
    have h := Finset.single_le_sum (fun y _ => (H.weight_pos y u).le) (Finset.mem_univ none)
    rwa [H.total] at h
  have h₂ : H.weight none u*markRef N ν w (H.posterior none u) (H.posterior none v) ≤
      (1+η)*((1+η)*((1+η)*X+K₁*μ*g)+K₂*μ*g) := by
    refine (mul_le_of_le_one_left hr hnone).trans
      ((slot_empty hd hw hν hμ (by linarith) hη u v).trans ?_)
    have h₃ : K₂*μ^2*g ≤ K₂*μ*g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l₄ p₂) hg
    have h₄ := mul_le_mul_of_nonneg_left h₁' (show 0 ≤ 1+η by positivity)
    have h₅ : 0 ≤ (1+η)*((1+η)*X+K₁*μ*g)+K₂*μ*g := by positivity
    have hm := markRef_nonneg (ν := ν) (w := w) hd hw u v
    have h₆ : 0 ≤ (1+η)*markRef N ν w u v+K₂*μ^2*g := by positivity
    exact mul_le_mul (by linarith) (add_le_add h₄ h₃) h₆ (by positivity)
  have h₃ : seen H (markRef N ν w) u v ≤
      (1+η)*((1+η)*((1+η)*X+K₁*μ*g)+K₂*μ*g)+K₃*μ*g := by
    unfold seen
    rw [Fintype.sum_option,Fintype.sum_sigma]
    refine add_le_add h₂ ?_
    rw [Fintype.sum_eq_single (⟨1,Finset.mem_singleton_self 1⟩ : ({1} : Finset ℕ))
      fun k hk => (hk (Subtype.ext (Finset.mem_singleton.mp k.2))).elim]
    exact slot_shown hd hw hν hμ (by linarith) u v _
  refine h₃.trans ?_
  have s₁ : η*η ≤ η := by nlinarith
  have s₂ : η*(η*η) ≤ η := by nlinarith [mul_le_mul_of_nonneg_left s₁ hη.le]
  have c₁ : (1+η)*((1+η)*(1+η)) ≤ 1+κ := by
    have : (1+η)*((1+η)*(1+η)) = 1+3*η+3*(η*η)+η*(η*η) := by ring
    linarith
  have c₂ : (1+η)*(1+η) ≤ 4 := by nlinarith
  have m₁ := mul_le_mul_of_nonneg_right c₁ hX
  have g₁ : 0 ≤ K₁*μ*g := by positivity
  have g₂ : 0 ≤ K₂*μ*g := by positivity
  have m₂ := mul_le_mul_of_nonneg_right c₂ g₁
  have m₃ := mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) g₂
  have m₄ : 4*(K₁*μ*g)+2*(K₂*μ*g)+K₃*μ*g ≤ a*g := by
    have h₄ : (4*K₁+2*K₂+K₃)*μ ≤ a := le_trans
      (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) hμ.le) l₃
    have := mul_le_mul_of_nonneg_right h₄ hg
    linarith
  change _ ≤ (1+κ)*X+a*g
  linarith

end Marks

namespace Route
open MarkFlow Marks Twin Split Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C)

/-- The message about the class. -/
def joined (u : Msg L) : Msg C :=
  ⟨fun c => ∑ l, if π.val l = c then u.val l else 0,
    fun c => Finset.sum_nonneg fun l _ => by split; exacts [u.property.1 l,le_rfl],by
    rw [Finset.sum_comm]
    simp [u.property.2]⟩

/-- All messages are spread inside the classes as the prior is. -/
def Even (A : Messages L) : Prop := ∀ z, A.w z = M.liftMsg π (joined π (A.w z))

variable {M π}

theorem even_field (he : M.Equitable π) {A : Messages L} (hA : Even M π A) (a : L) (z : A.Z) :
    M.field a (A.w z) = (M.quotient π).field (π.val a) (joined π (A.w z)) := by
  conv_lhs => rw [hA z]
  exact M.field_lift π he a _

/-- A handful of even marks only depends on the class. -/
theorem even_handful (he : M.Equitable π) {A : Messages L} (hA : Even M π A) (K : Finset ℕ)
    {τ : ℝ} (hτ : 0 < τ) (a : L) : (handful M A.w K A.pos hτ).kernel a =
      (handful (M.quotient π) (fun z => joined π (A.w z)) K A.pos hτ).kernel (π.val a) := by
  apply weights_ext
  intro o
  change chance A.ν τ K (fun z => M.field a (A.w z)) (strength M A.ν A.w a) o =
    chance A.ν τ K (fun z => (M.quotient π).field (π.val a) (joined π (A.w z)))
      (strength (M.quotient π) A.ν (fun z => joined π (A.w z)) (π.val a)) o
  have h : (fun z => M.field a (A.w z)) =
      fun z => (M.quotient π).field (π.val a) (joined π (A.w z)) := funext (even_field he hA a)
  have h' : strength M A.ν A.w a =
      strength (M.quotient π) A.ν (fun z => joined π (A.w z)) (π.val a) := by
    unfold strength
    exact congrArg _ h
  rw [h,h']

/-- Joining messages is compatible with joining labels. -/
theorem joined_coarser {A B : Messages L} {g : B.Z → A.Z}
    (hg : ∀ i l, ∑ z, (B.ν.weight z*(B.w z).val l)*(open scoped Classical in
      if g z = i then 1 else 0) = A.ν.weight i*(A.w i).val l) (i : A.Z) (c : C) :
    ∑ z, B.ν.weight z*(joined π (B.w z)).val c*(open scoped Classical in
      if g z = i then 1 else 0) = A.ν.weight i*(joined π (A.w i)).val c := by
  classical
  have h (z : B.Z) : B.ν.weight z*(joined π (B.w z)).val c*(if g z = i then (1:ℝ) else 0) =
      ∑ l, if π.val l = c then B.ν.weight z*(B.w z).val l*(if g z = i then 1 else 0) else 0 := by
    change B.ν.weight z*(∑ l, if π.val l = c then (B.w z).val l else 0)*_ = _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by split <;> simp
  have h₁ : ∑ z, B.ν.weight z*(joined π (B.w z)).val c*(if g z = i then (1:ℝ) else 0) =
      A.ν.weight i*(joined π (A.w i)).val c := by
    simp only [h]
    rw [Finset.sum_comm]
    change _ = A.ν.weight i*(∑ l, if π.val l = c then (A.w i).val l else 0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split
    · rw [← hg i l]
    · simp
  rw [← h₁]

/-- The observations of one vertex can be made last, and its stored marks after
all its other observations. -/
theorem store_last (S : Sizes) {μ : ℝ} (hμ : 0 < μ) (A : Messages L) (m : ℕ) {n : ℕ} (i : Fin n) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (R : Side (Labels n L) Ω), ∀ (F : Pair (Labels n L)) P Q,
      twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel F P Q =
        twin R.kernel R.kernel (twin ((store M S A).atLabel i).kernel
          ((store M S A).atLabel i).kernel F) P Q := by
  let W := bundle M π S hμ A m
  let H := fun j : Fin n => W.atLabel j
  let T : Side L _ := Side.tensor fun _ : Fin m => slot M hμ A
  let G := gate (Side.classNoise π) S.hz
  let R := others H (fun _ => true) i
  let R' := (R.append (T.atLabel i)).append (G.atLabel i)
  refine ⟨_,inferInstance,R',fun F P Q => ?_⟩
  have e₁ : twin (W.column n).kernel (W.column n).kernel F P Q =
      twin (W.atLabel i).kernel (W.atLabel i).kernel (twin R.kernel R.kernel F) P Q :=
    congrFun (congrFun (twin_split H (fun _ => true) i F) P) Q
  rw [e₁,twin_comm (W.atLabel i) (W.atLabel i) R R]
  have e₂ (F : Pair (Labels n L)) (P Q) : twin (W.atLabel i).kernel (W.atLabel i).kernel F P Q =
      twin (T.atLabel i).kernel (T.atLabel i).kernel (twin (G.atLabel i).kernel (G.atLabel i).kernel
        (twin ((store M S A).atLabel i).kernel ((store M S A).atLabel i).kernel F)) P Q := by
    have h₁ : twin (W.atLabel i).kernel (W.atLabel i).kernel F P Q =
        twin ((store M S A).atLabel i).kernel ((store M S A).atLabel i).kernel
          (twin (T.atLabel i).kernel (T.atLabel i).kernel
            (twin (G.atLabel i).kernel (G.atLabel i).kernel F)) P Q := by
      have := twin_append ((((store M S A).atLabel i).append (T.atLabel i)))
        ((((store M S A).atLabel i).append (T.atLabel i))) (G.atLabel i) (G.atLabel i) P Q F
      refine this.trans ?_
      exact twin_append _ _ _ _ P Q _
    rw [h₁,twin_comm]
    congr 1
    funext P Q
    exact twin_comm _ _ _ _ _ _ _
  rw [show twin (W.atLabel i).kernel (W.atLabel i).kernel F = twin (T.atLabel i).kernel
    (T.atLabel i).kernel (twin (G.atLabel i).kernel (G.atLabel i).kernel
      (twin ((store M S A).atLabel i).kernel ((store M S A).atLabel i).kernel F)) from
        funext fun P => funext fun Q => e₂ F P Q]
  rw [twin_append,twin_append]

section paid
variable (he : M.Equitable π) {S : Sizes} {A : Messages L} (hA : Even M π A) {c₀ κ a μ : ℝ}
  (hμ : 0 < μ)

/-- The information rate of the marks of the path. -/
def rateRef (M : SBM L) (π : Grouping L C) (A : Messages L) : Msg C → Msg C → ℝ :=
  markRef (M.quotient π) A.ν fun z => joined π (A.w z)

include he hA in
/-- The distance of the class posteriors is dominated on average. -/
theorem store_paid (h : ∀ u v : Msg C, c₀*seen (handful (M.quotient π)
      (fun z => joined π (A.w z)) (Finset.range (S.N+1)) A.pos S.hθ) gapSq u v ≤
        seen (handful (M.quotient π) (fun z => joined π (A.w z)) (Finset.range (S.N+1)) A.pos S.hθ)
          (rateRef M π A) u v) (m : ℕ) {n : ℕ} (i : Fin n) (P Q : FiniteLaw (Labels n L)) :
    c₀*twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
      (fun P Q => gapSq (coarse π P i) (coarse π Q i)) P Q ≤
      twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
        (refAt π (rateRef M π A) i) P Q := by
  obtain ⟨Ω,_,R,hR⟩ := store_last (M := M) (π := π) S hμ A m i
  rw [hR,hR,← twin_mul]
  refine twin_mono _ _ _ _ fun P Q => ?_
  have hk := even_handful he hA (Finset.range (S.N+1)) S.hθ
  have e₁ := class_twin (W := store M S A) hk P Q i gapSq
  have e₂ := class_twin (W := store M S A) hk P Q i (rateRef M π A)
  change c₀*twin _ _ (refAt π gapSq i) P Q ≤ _
  rw [e₁,e₂]
  exact h _ _

include he hA in
/-- The information rate is paid by the slot on average. -/
theorem slot_paid (hκ : κ ∈ Set.Ioc (0:ℝ) 1) (hc₀ : 0 < c₀)
    (h : ∀ u v : Msg C, c₀*seen (handful (M.quotient π)
      (fun z => joined π (A.w z)) (Finset.range (S.N+1)) A.pos S.hθ) gapSq u v ≤
        seen (handful (M.quotient π) (fun z => joined π (A.w z)) (Finset.range (S.N+1)) A.pos S.hθ)
          (rateRef M π A) u v)
    (h' : ∀ u v : Msg C, rateRef M π A u v ≤ (1+κ/16)*(1/μ*Pin.KL
        ((handful (M.quotient π) (fun z => joined π (A.w z)) {1} A.pos hμ).prob u)
        ((handful (M.quotient π) (fun z => joined π (A.w z)) {1} A.pos hμ).prob v))+
          c₀*κ/64*gapSq u v ∧
      seen (handful (M.quotient π) (fun z => joined π (A.w z)) {1} A.pos hμ) (rateRef M π A) u v ≤
        (1+κ/16)*(1/μ*Pin.KL
        ((handful (M.quotient π) (fun z => joined π (A.w z)) {1} A.pos hμ).prob u)
        ((handful (M.quotient π) (fun z => joined π (A.w z)) {1} A.pos hμ).prob v))+
          c₀*κ/64*gapSq u v) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) {n : ℕ} (i : Fin n) (P Q : FiniteLaw (Labels n L)) :
    twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
      (fun P Q => (1-q)*refAt π (rateRef M π A) i P Q+
        q*twin ((slot M hμ A).atLabel i).kernel ((slot M hμ A).atLabel i).kernel
          (refAt π (rateRef M π A) i) P Q) P Q ≤
      (1+κ/4)*(1/μ)*twin ((bundle M π S hμ A m).column n).kernel
        ((bundle M π S hμ A m).column n).kernel (markCost (slot M hμ A) i) P Q := by
  have hκ₀ := hκ.1
  let U := (bundle M π S hμ A m).column n
  let G : Pair (Labels n L) := fun P Q => gapSq (coarse π P i) (coarse π Q i)
  let X := 1/μ*twin U.kernel U.kernel (markCost (slot M hμ A) i) P Q
  have hk := even_handful he hA {1} hμ
  have hX : 0 ≤ X := mul_nonneg (by positivity)
    (twin_nonneg _ _ _ _ fun P Q => markCost_nonneg _ _ _ _)
  have hG : 0 ≤ twin U.kernel U.kernel G P Q := twin_nonneg _ _ _ _ fun P Q => gapSq_nonneg _ _
  -- the pointwise bounds
  have point (P Q : FiniteLaw (Labels n L)) : refAt π (rateRef M π A) i P Q ≤
        (1+κ/16)*(1/μ)*markCost (slot M hμ A) i P Q+c₀*κ/64*G P Q ∧
      twin ((slot M hμ A).atLabel i).kernel ((slot M hμ A).atLabel i).kernel
        (refAt π (rateRef M π A) i) P Q ≤
          (1+κ/16)*(1/μ)*markCost (slot M hμ A) i P Q+c₀*κ/64*G P Q := by
    have e₁ := class_twin (W := slot M hμ A) hk P Q i (rateRef M π A)
    have e₂ := class_cost (W := slot M hμ A) hk P Q i
    rw [e₁,e₂]
    have := h' (coarse π P i) (coarse π Q i)
    exact ⟨this.1.trans_eq (by ring),this.2.trans_eq (by ring)⟩
  have hmix (P Q : FiniteLaw (Labels n L)) : (1-q)*refAt π (rateRef M π A) i P Q+
      q*twin ((slot M hμ A).atLabel i).kernel ((slot M hμ A).atLabel i).kernel
        (refAt π (rateRef M π A) i) P Q ≤
        (1+κ/16)*(1/μ)*markCost (slot M hμ A) i P Q+c₀*κ/64*G P Q := by
    have h₁ := mul_le_mul_of_nonneg_left (point P Q).1 (sub_nonneg.mpr hq.2)
    have h₂ := mul_le_mul_of_nonneg_left (point P Q).2 hq.1
    linarith
  have lin : twin U.kernel U.kernel (fun P Q => (1+κ/16)*(1/μ)*markCost (slot M hμ A) i P Q+
      c₀*κ/64*G P Q) P Q = (1+κ/16)*X+c₀*κ/64*twin U.kernel U.kernel G P Q := by
    rw [twin_add,twin_mul _ _ P Q ((1+κ/16)*(1/μ)),twin_mul _ _ P Q (c₀*κ/64)]
    ring
  have h₁ := twin_mono U.kernel U.kernel P Q hmix
  have h₂ := twin_mono U.kernel U.kernel P Q fun P Q => (point P Q).1
  rw [lin] at h₁ h₂
  have h₃ : c₀*twin U.kernel U.kernel G P Q ≤ _ := store_paid he hA hμ h m i P Q
  -- the distance is paid
  have h₄ : c₀*twin U.kernel U.kernel G P Q ≤ 2*(1+κ/16)*X := by
    have h₅ := h₃.trans h₂
    have h₆ : c₀*κ/64*twin U.kernel U.kernel G P Q ≤ 1/2*(c₀*twin U.kernel U.kernel G P Q) := by
      have := mul_nonneg hc₀.le hG
      nlinarith [hκ.2]
    linarith
  refine h₁.trans ?_
  have h₇ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ κ/64 by positivity)
  have e : (1+κ/4)*(1/μ)*twin U.kernel U.kernel (markCost (slot M hμ A) i) P Q = (1+κ/4)*X := by
    ring
  change _ ≤ (1+κ/4)*(1/μ)*twin U.kernel U.kernel (markCost (slot M hμ A) i) P Q
  rw [e]
  nlinarith [hκ.2,mul_nonneg hκ₀.le hX,mul_nonneg (mul_nonneg hκ₀.le hκ₀.le) hX]

end paid

end Route
end Visibility

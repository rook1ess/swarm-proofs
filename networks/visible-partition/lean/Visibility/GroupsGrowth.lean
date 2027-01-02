module
public import Visibility.GroupsRate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The differential inequality along the path and its integrated form. -/

set_option linter.unusedSectionVars false

namespace Twin
variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
  {Z : S → Type*} [∀ s, Fintype (Z s)] (H : (s : S) → Side X (Z s))

theorem twin_diag_mono (K : X → FiniteLaw Y) {F G : Pair X} (h : ∀ P, F P P ≤ G P P)
    (P : FiniteLaw X) : twin K K F P P ≤ twin K K G P P :=
  expect_mono _ fun _ => h _

theorem averaged_diag_mono (p : S → ℝ) {F G : Pair X} (h : ∀ P, F P P ≤ G P P)
    (P : FiniteLaw X) : averaged H p F P P ≤ averaged H p G P P :=
  expect_mono _ fun _ => twin_diag_mono _ h _

/-- A quantity whose growth is at most proportional to itself. -/
theorem growth {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ D, HasDerivAt f D s ∧ D ≤ K*(1+f s)) :
    1+f 1 ≤ Real.exp K*(1+f 0) := by
  let g := fun s => Real.exp (-(K*s))*(1+f s)
  have hd (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : ∃ D, HasDerivAt g D s ∧ D ≤ 0 := by
    obtain ⟨D,hD,hle⟩ := h s hs
    have h₁ : HasDerivAt (fun s : ℝ => Real.exp (-(K*s))) (Real.exp (-(K*s))*(-(K*1))) s :=
      (((hasDerivAt_id' s).const_mul K).neg).exp
    refine ⟨_,h₁.mul (hD.const_add 1),?_⟩
    have := Real.exp_pos (-(K*s))
    nlinarith
  have hc : ContinuousOn g (Set.Icc 0 1) := fun s hs =>
    (hd s hs).choose_spec.1.continuousAt.continuousWithinAt
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1) hc
    (fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have := (hd s (interior_subset hs)).choose_spec
      rw [this.1.deriv]
      exact this.2)
  have h₂ := ha (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g,mul_one,mul_zero,neg_zero,Real.exp_zero,one_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos K).le
  rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h₃

end Twin

namespace Split
open SBM MarkFlow Twin Astra.Binary Leaf Walk
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C) {n : ℕ} {z d b : ℝ}
  {Z O : Type*} [Fintype Z] [Fintype O] (R : Side L Z) (J : ℕ) (U : Side (Labels n L) O)

section rules
variable (q x : ℝ) {F G : Pair (Labels n L)} (P Q : FiniteLaw (Labels n L))

theorem staged_mono (h : ∀ P Q, F P Q ≤ G P Q) :
    staged M π R J U q x F P Q ≤ staged M π R J U q x G P Q :=
  averaged_mono _ _ (fun P Q => twin_mono _ _ P Q fun P Q => twin_mono _ _ P Q h) P Q

theorem staged_add (F G : Pair (Labels n L)) :
    staged M π R J U q x (fun P Q => F P Q+G P Q) P Q =
      staged M π R J U q x F P Q+staged M π R J U q x G P Q := by
  unfold staged
  rw [← averaged_add]
  congr 1
  funext P Q
  rw [← twin_add]
  congr 1
  funext P Q
  exact twin_add _ _ P Q

theorem staged_mul (c : ℝ) (F : Pair (Labels n L)) :
    staged M π R J U q x (fun P Q => c*F P Q) P Q = c*staged M π R J U q x F P Q := by
  unfold staged
  rw [← averaged_mul]
  congr 1
  funext P Q
  rw [← twin_mul]
  congr 1
  funext P Q
  exact twin_mul _ _ P Q c

theorem staged_const (c : ℝ) : staged M π R J U q x (fun _ _ => c) P Q = c := by
  unfold staged
  have h : (twin U.kernel U.kernel (twin (M.channel x) ((M.flatten π).channel x)
      fun _ _ => c)) = fun _ _ => c := by
    funext P Q
    have : (twin (M.channel (n := n) x) ((M.flatten π).channel x) fun _ _ => c) =
        fun _ _ => c := by
      funext P Q
      exact twin_const _ _ P Q c
    rw [this]
    exact twin_const _ _ P Q c
  rw [h]
  exact averaged_const _ _ c P Q

theorem staged_nonneg (h : ∀ P Q, 0 ≤ F P Q) : 0 ≤ staged M π R J U q x F P Q := by
  rw [← staged_const M π R J U q x P Q 0]
  exact staged_mono M π R J U q x P Q h

theorem staged_sum {I : Type*} (s : Finset I) (F : I → Pair (Labels n L)) :
    staged M π R J U q x (fun P Q => ∑ i ∈ s, F i P Q) P Q =
      ∑ i ∈ s, staged M π R J U q x (F i) P Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using staged_const M π R J U q x P Q 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [staged_add,ih]

end rules

theorem window_sum {I : Type*} (s : Finset I) (F : I → Pair (Labels n L))
    (P Q : FiniteLaw (Labels n L)) :
    window π z (fun P Q => ∑ i ∈ s, F i P Q) P Q = ∑ i ∈ s, window π z (F i) P Q := by
  simp only [window,thin_sum]
  exact intervalIntegral.integral_finsetSum fun i _ => thin_integrable π (F i) P Q _ _

/-- The chance, after the thin layer, that the posteriors are not typical. -/
def atypical (ref : Msg C → Msg C → ℝ) (ε δ z : ℝ) : Pair (Labels n L) := fun P Q =>
  window π z (fun P' Q' => hit (fun P' => ¬Typical M π ref ε δ (coarse π Q) P' Q') P') P Q

set_option maxHeartbeats 800000 in
/-- The differential inequality. The reference quantities dominate the distance
of the class posteriors, and are paid by the marks, on average over the common
observations `U`. -/
theorem drift_rate (hd : 0 < d) (hb : d ≤ b) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) {c₀ κ : ℝ} (hc₀ : 0 < c₀)
    (hκ : κ ∈ Set.Ioc (0:ℝ) 1) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ z ∈ Set.Ioc (0:ℝ) (1/2), ∀ X A : ℝ, 0 ≤ X → 0 ≤ A →
      ∃ B : ℝ, 0 < B ∧ ∀ ref : Msg C → Msg C → ℝ, (∀ u v, 0 ≤ ref u v) →
        ∀ {Λ : ℝ}, 0 < Λ → ∀ {n : ℕ} [NeZero n] {Z O : Type*} [Fintype Z] [Fintype O]
        (R : Side L Z) (J : ℕ) (U : Side (Labels n L) O)
        {x q : ℝ → ℝ} {x' q' τ : ℝ}, HasDerivAt x x' τ → HasDerivAt q q' τ → 0 ≤ x' →
          q'*J = -((1+κ)*Λ*x') → q τ ∈ Set.Ioo (0:ℝ) 1 → q' ≤ 0 →
          Small (x τ/n) b → x τ ≤ X →
        (∀ (i : Fin n) P Q, c₀*twin U.kernel U.kernel (fun P Q =>
          gapSq (coarse π P i) (coarse π Q i)) P Q ≤
            twin U.kernel U.kernel (refAt π ref i) P Q) →
        (∀ (i : Fin n) P Q, twin U.kernel U.kernel (fun P Q =>
          (1-q τ)*refAt π ref i P Q+q τ*twin (R.atLabel (n := n) i).kernel (R.atLabel i).kernel
            (refAt π ref i) P Q) P Q ≤
              (1+κ/4)*Λ*twin U.kernel U.kernel (markCost R i) P Q) →
        ∀ P : FiniteLaw (Labels n L),
          staged M π R J U (q τ) (x τ) (window π z fun P _ => hiddenPart M π P) P P ≤ A →
          n*staged M π R J U (q τ) (x τ) (atypical M π ref ε δ z) P P ≤
            A*(1+total M π R J U z (q τ) (x τ) P P) →
          ∃ D, HasDerivAt (fun s => total M π R J U z (q s) (x s) P P) D τ ∧
            D ≤ x'*B*(1+total M π R J U z (q τ) (x τ) P P) := by
  have hκ₀ := hκ.1
  have hκ₁ := hκ.2
  obtain ⟨ε,δ,hε,hδ,h⟩ := drift_window M π hd hb hm hw hκ.1 (a := κ*c₀/8) (by positivity)
  refine ⟨ε,δ,hε,hδ,fun z hz X A hX hA => ?_⟩
  obtain ⟨B₀,hB₀,h⟩ := h z hz
  have hbp := hd.trans_le hb
  have hk : 0 ≤ 34*b^3/d := by positivity
  refine ⟨B₀*(1+A+A)+34*b^3/d*X,by positivity,?_⟩
  intro ref hr Λ hΛ n _ Z O _ _ R J U x q x' q' τ hx hq hx' hqJ hq₀ hq' sm hxX hR₁ hR₂ P hJ hS
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc : 0 < (1+κ/4)*Λ := by positivity
  obtain ⟨D,hD,hle⟩ := total_deriv (M := M) (π := π) (R := R) (U := U) (J := J) hz.1.le hd hm hw hc
    hx hq hx' hq' hq₀ sm hR₂ P
  refine ⟨D,hD,hle.trans ?_⟩
  let E := fun F : Pair (Labels n L) => staged M π R J U (q τ) (x τ) F P P
  let T := total M π R J U z (q τ) (x τ) P P
  let K := E (window π z (refs π ref))
  let G := M.network sm fun a e => (hm a e).2
  let G' := (M.flatten π).network sm fun a e => (hw (π.val a) (π.val e)).2
  -- the whole is at least what the thin layer costs
  have h₁ : E (windowCost π z) ≤ T := by
    refine averaged_diag_mono _ _ (fun P => twin_diag_mono _ (fun P => ?_) P) P
    exact windowCost_le π hz.1.le G G' P
  have hT : 0 ≤ T := by
    refine averaged_nonneg _ _ (fun P Q => twin_nonneg _ _ P Q fun P Q =>
      window_nonneg π hz.1.le (fun P Q => ?_) P Q) P P
    exact cost_nonneg G G' P Q
  -- sums over the vertices
  have split (F : Fin n → Pair (Labels n L)) :
      E (window π z fun P Q => ∑ i, F i P Q) = ∑ i, E (window π z (F i)) := by
    have : window π z (fun P Q => ∑ i, F i P Q) = fun P Q => ∑ i : Fin n, window π z (F i) P Q := by
      funext P Q
      exact window_sum π Finset.univ _ P Q
    rw [this]
    exact staged_sum M π R J U _ _ P P Finset.univ _
  have e₁ : K = ∑ i, E (window π z (refAt π ref i)) := split fun i => refAt π ref i
  have hK : 0 ≤ K := staged_nonneg M π R J U _ _ P P fun P Q =>
    window_nonneg π hz.1.le (fun P Q => Finset.sum_nonneg fun i _ => hr _ _) P Q
  -- the distance of the posteriors
  have h₂ : c₀*E (window π z (apart π)) ≤ K := by
    rw [show E (window π z (apart π)) = ∑ i, E (window π z fun P Q =>
      gapSq (coarse π P i) (coarse π Q i)) from split _,e₁,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change c₀*staged M π R J U (q τ) (x τ) _ P P ≤ staged M π R J U (q τ) (x τ) _ P P
    rw [← staged_mul]
    refine averaged_mono _ _ (fun P Q => ?_) P P
    have e₂ (F : Pair (Labels n L)) : twin U.kernel U.kernel
        (twin (M.channel (x τ)) ((M.flatten π).channel (x τ)) (window π z F)) P Q =
        window π z (twin G.kernel G'.kernel (twin U.kernel U.kernel F)) P Q := by
      rw [← inward G G']
      congr 1
      funext P Q
      exact twin_window π G G' F P Q
    have e₃ : (fun P Q => c₀*window π z (fun P Q =>
        gapSq (coarse π P i) (coarse π Q i)) P Q : Pair (Labels n L)) =
        window π z (fun P Q => c₀*gapSq (coarse π P i) (coarse π Q i)) := by
      funext P Q
      exact (window_mul π c₀ _ P Q).symm
    rw [e₃,e₂,e₂]
    refine window_mono π hz.1.le (fun P Q => twin_mono _ _ P Q fun P Q => ?_) P Q
    have := hR₁ i P Q
    rwa [← twin_mul] at this
  have h₃ : q'*(J/((1+κ/4)*Λ))*K ≤ -(x'*((1+κ/2)*K)) := by
    have e : q'*(J/((1+κ/4)*Λ))*K = -(x'*((1+κ)/(1+κ/4)*K)) := by
      rw [← mul_div_assoc,hqJ]
      field_simp
    rw [e]
    apply neg_le_neg
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hK) hx'
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [← e₁] at hle ⊢
  have h₅ : E (window π z (pairKL M (M.flatten π))) ≤ (1+κ/4)*K+
      2*(κ*c₀/8)*E (window π z (apart π))+
      B₀*(E (windowCost π z)+1+E (window π z fun P _ => hiddenPart M π P)+
        n*E (atypical M π ref ε δ z)) := by
    have := staged_mono M π R J U (q τ) (x τ) P P
      (F := window π z (pairKL M (M.flatten π)))
      (G := fun P Q => (1+κ/4)*window π z (refs π ref) P Q+(2*(κ*c₀/8)*window π z (apart π) P Q+
        B₀*(windowCost π z P Q+(1+
        (window π z (fun P _ => hiddenPart M π P) P Q+n*atypical M π ref ε δ z P Q)))))
      fun P Q => (h ref hr P Q).trans_eq (by unfold atypical; ring)
    apply this.trans_eq
    rw [staged_add,staged_mul,staged_add M π R J U _ _ P P
        (fun P Q => 2*(κ*c₀/8)*window π z (apart π) P Q),
      staged_mul M π R J U _ _ P P (2*(κ*c₀/8)) (window π z (apart π)),
      staged_mul M π R J U _ _ P P B₀ fun P Q => windowCost π z P Q+(1+
        (window π z (fun P _ => hiddenPart M π P) P Q+n*atypical M π ref ε δ z P Q)),
      staged_add,staged_add M π R J U _ _ P P (fun _ _ => 1),staged_const,
      staged_add M π R J U _ _ P P (window π z fun P _ => hiddenPart M π P),
      staged_mul M π R J U _ _ P P (n:ℝ) (atypical M π ref ε δ z)]
    ring
  have h₆ : B₀*(E (windowCost π z)+1+E (window π z fun P _ => hiddenPart M π P)+
        n*E (atypical M π ref ε δ z)) ≤ B₀*((1+A+A)*(1+T)) := by
    refine mul_le_mul_of_nonneg_left ?_ hB₀.le
    change _+1+staged M π R J U (q τ) (x τ) _ P P+n*staged M π R J U (q τ) (x τ) _ P P ≤ _
    have := mul_nonneg hA hT
    change n*_ ≤ A*(1+T) at hS
    linarith
  have h₇ : 34*b^3/d*x τ*(z/2) ≤ 34*b^3/d*X*(1+T) := by
    have hx₀ : 0 < x τ := by
      have := mul_pos sm.pos hn
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    have e₁ : 34*b^3/d*x τ ≤ 34*b^3/d*X := mul_le_mul_of_nonneg_left hxX hk
    exact mul_le_mul e₁ (by linarith [hz.2]) (by linarith [hz.1]) (by positivity)
  have h₈ : E (window π z (pairKL M (M.flatten π))) ≤ (1+κ/2)*K+B₀*((1+A+A)*(1+T)) := by
    have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ κ/4 by positivity)
    linarith
  have h₉ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₈ h₇) hx') h₃
  apply h₉.trans_eq
  ring

end Split
end Visibility

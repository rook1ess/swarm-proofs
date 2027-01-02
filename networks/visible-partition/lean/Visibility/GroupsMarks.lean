module
public import Visibility.GroupsStage

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Edges are added while marks are removed. The derivative of the relative
entropy along such a path. -/

set_option linter.unusedSectionVars false

namespace Twin
open Pin Real Astra.Binary
variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  {Z : S → Type*} [∀ s, Fintype (Z s)] (H : (s : S) → Side X (Z s))

/-- A quantity averaged over the switches is paid by what the marks that are off
would add, if this holds for one switch. -/
theorem switch_pay {q c : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (s : S) {F G : Pair X}
    (h : ∀ P Q, (1-q)*F P Q+q*twin (H s).kernel (H s).kernel F P Q ≤ c*G P Q)
    (P Q : FiniteLaw X) :
    averaged H (fun _ => q) F P Q ≤ c*(coins fun _ : S => q).expect fun B =>
      if B s then 0 else 1/(1-q)*twin (shown H B).kernel (shown H B).kernel G P Q := by
  have hq' : ∀ _ : S, q ∈ Set.Ioo (0:ℝ) 1 := fun _ => hq
  have hp : 0 < 1-q := sub_pos.mpr hq.2
  rw [averaged,coins_off hq' s,← expect_mul_left]
  refine expect_mono _ fun B => ?_
  cases hB : B s
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [shown_toggle H hB]
    have h₁ := twin_mono (shown H B).kernel (shown H B).kernel P Q h
    rw [twin_add,twin_mul _ _ P Q (1-q),twin_mul _ _ P Q q,twin_mul _ _ P Q c] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (one_div_nonneg.mpr hp.le)
    have e : 1/(1-q)*((1-q)*twin (shown H B).kernel (shown H B).kernel F P Q+
        q*twin (shown H B).kernel (shown H B).kernel (twin (H s).kernel (H s).kernel F) P Q) =
        twin (shown H B).kernel (shown H B).kernel F P Q+
        q/(1-q)*twin (shown H B).kernel (shown H B).kernel (twin (H s).kernel (H s).kernel F) P Q := by
      field_simp
    rw [e] at h₂
    exact h₂.trans_eq (by ring)
  · simp

end Twin

namespace Split
open SBM MarkFlow Twin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C) {n : ℕ} {z d b : ℝ}
  {Z O : Type*} [Fintype Z] [Fintype O] (R : Side L Z) (J : ℕ) (U : Side (Labels n L) O)

/-- Independent marks, `J` at every vertex. -/
def marks (s : Fin n × Fin J) : Side (Labels n L) Z := R.atLabel s.1

/-- The mean over the marks and a fixed common experiment, then the graph. -/
def staged (q x : ℝ) (F : Pair (Labels n L)) : Pair (Labels n L) :=
  averaged (marks R J) (fun _ => q) (twin U.kernel U.kernel
    (twin (M.channel x) ((M.flatten π).channel x) F))

/-- The relative entropy of all data, integrated over the thickness of the layer. -/
def total (z q x : ℝ) : Pair (Labels n L) :=
  averaged (marks R J) (fun _ => q) (twin U.kernel U.kernel
    (window π z (cost (M.channel x) ((M.flatten π).channel x))))

/-- The relative entropy of one mark at a vertex. -/
def markCost (i : Fin n) : Pair (Labels n L) :=
  cost (R.atLabel (n := n) i).kernel (R.atLabel i).kernel

theorem markCost_nonneg (i : Fin n) (P Q : FiniteLaw (Labels n L)) : 0 ≤ markCost R i P Q :=
  cost_nonneg _ _ _ _

/-- A reference quantity at one vertex. -/
def refAt (ref : Msg C → Msg C → ℝ) (i : Fin n) : Pair (Labels n L) := fun P Q =>
  ref (coarse π P i) (coarse π Q i)

variable {M π R U J}

/-- Common observations can be made last. -/
theorem inward {Y : Type*} [Fintype Y] (G G' : Side (Labels n L) Y) (F : Pair (Labels n L))
    (P Q : FiniteLaw (Labels n L)) :
    twin U.kernel U.kernel (window π z (twin G.kernel G'.kernel F)) P Q =
      window π z (twin G.kernel G'.kernel (twin U.kernel U.kernel F)) P Q := by
  rw [twin_window π U U]
  congr 1
  funext P Q
  exact twin_comm _ _ _ _ _ _ _

/-- The derivative along a path that gains edges and loses marks. The reference
quantities only have to be paid by the marks on average over the common
observations. -/
theorem total_deriv [NeZero n] (hz : 0 ≤ z) (hd : 0 < d)
    (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) {ref : Msg C → Msg C → ℝ}
    {c : ℝ} (hc : 0 < c)
    {x q : ℝ → ℝ} {x' q' τ : ℝ} (hx : HasDerivAt x x' τ) (hq : HasDerivAt q q' τ)
    (hx' : 0 ≤ x') (hq' : q' ≤ 0) (hq₀ : q τ ∈ Set.Ioo (0:ℝ) 1) (sm : Small (x τ/n) b)
    (hR : ∀ (i : Fin n) (P Q : FiniteLaw (Labels n L)), twin U.kernel U.kernel (fun P Q =>
      (1-q τ)*refAt π ref i P Q+q τ*twin (R.atLabel (n := n) i).kernel (R.atLabel i).kernel
        (refAt π ref i) P Q) P Q ≤ c*twin U.kernel U.kernel (markCost R i) P Q)
    (P : FiniteLaw (Labels n L)) :
    ∃ D, HasDerivAt (fun s => total M π R J U z (q s) (x s) P P) D τ ∧
      D ≤ x'*(staged M π R J U (q τ) (x τ) (window π z (pairKL M (M.flatten π))) P P+
          34*b^3/d*x τ*(z/2))+
        q'*(J/c)*∑ i, staged M π R J U (q τ) (x τ) (window π z (refAt π ref i)) P P := by
  classical
  let N := M.flatten π
  have hn : ∀ a e, N.kernel a e ∈ Set.Icc d b := fun a e => hw _ _
  let G := M.network sm fun a e => (hm a e).2
  let G' := N.network sm fun a e => (hn a e).2
  have hG : G.kernel = M.channel (x τ) := rfl
  have hG' : G'.kernel = N.channel (x τ) := rfl
  let K := 34*b^3/d*x τ
  choose slope hs using fun P Q : FiniteLaw (Labels n L) => density_deriv M N hd hm hn sm P Q
  let F : ℝ → Pair (Labels n L) := fun s =>
    twin U.kernel U.kernel (window π z (cost (M.channel (x s)) (N.channel (x s))))
  let F' : Pair (Labels n L) :=
    twin U.kernel U.kernel (window π z fun P Q => slope P Q*x')
  have hF (P Q) : HasDerivAt (fun s => F s P Q) (F' P Q) τ :=
    twin_deriv _ _ (fun P Q => window_deriv π (fun P Q => by
      have h := (hs P Q).1.comp τ hx
      exact h) P Q) P Q
  have h := averaged_deriv (H := marks R J) (p := fun s _ => q s) (v := fun _ => q')
    (F := F) (F' := F') (fun _ => hq₀) (fun _ => hq) hF P P
  refine ⟨_,h,?_⟩
  -- the edges
  have h₁ : averaged (marks R J) (fun _ => q τ) F' P P ≤
      x'*(staged M π R J U (q τ) (x τ) (window π z (pairKL M N)) P P+K*(z/2)) := by
    have hp (P Q : FiniteLaw (Labels n L)) : window π z (fun P Q => slope P Q*x') P Q ≤
        x'*(twin (M.channel (x τ)) (N.channel (x τ)) (window π z (pairKL M N)) P Q+K*(z/2)) := by
      have e₁ := twin_window π (z := z) G G' (pairKL M N) P Q
      rw [hG,hG'] at e₁
      rw [e₁,mul_comm K (z/2),← window_const π K P Q,← window_add,← window_mul]
      refine window_mono π hz (fun P Q => ?_) P Q
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hs P Q).2 hx'
    have hp' := averaged_mono (marks R J) (fun _ => q τ) (fun P Q =>
      twin_mono U.kernel U.kernel P Q hp) P P
    apply hp'.trans_eq
    have e₂ : averaged (marks R J) (fun _ => q τ) (twin U.kernel U.kernel fun P Q =>
        x'*(twin (M.channel (x τ)) (N.channel (x τ)) (window π z (pairKL M N)) P Q+K*(z/2))) P P =
        x'*averaged (marks R J) (fun _ => q τ) (fun P Q => twin U.kernel U.kernel
          (twin (M.channel (x τ)) (N.channel (x τ)) (window π z (pairKL M N))) P Q+K*(z/2)) P P := by
      rw [← averaged_mul]
      congr 1
      funext P Q
      have e₃ := twin_mul U.kernel U.kernel (F := fun P Q =>
        twin (M.channel (x τ)) (N.channel (x τ)) (window π z (pairKL M N)) P Q+K*(z/2)) P Q x'
      rw [e₃,twin_add,twin_const]
    rw [e₂,averaged_add,averaged_const]
    rfl
  -- the marks
  let Θ := fun i : Fin n => twin U.kernel U.kernel
    (window π z (twin (M.channel (x τ)) (N.channel (x τ)) (markCost R i)))
  have hΘ (i) (P Q) : 0 ≤ Θ i P Q := twin_nonneg _ _ _ _ fun P Q =>
    window_nonneg π hz (fun P Q => twin_nonneg _ _ _ _ (markCost_nonneg R i)) P Q
  have hdiag (s : Fin n × Fin J) (P : FiniteLaw (Labels n L)) :
      twin (marks R J s).kernel (marks R J s).kernel (F τ) P P-F τ P P = Θ s.1 P P := by
    let A : Side (Labels n L) Z := R.atLabel s.1
    have e₁ : twin A.kernel A.kernel (F τ) P P = twin U.kernel U.kernel
        (window π z (twin A.kernel A.kernel (cost (M.channel (x τ)) (N.channel (x τ))))) P P := by
      change twin A.kernel A.kernel (twin U.kernel U.kernel _) P P = _
      rw [twin_comm]
      exact twin_diag _ (fun P => twin_window π A A _ P P) P
    change twin A.kernel A.kernel (F τ) P P-twin U.kernel U.kernel _ P P = _
    rw [e₁,← twin_sub]
    refine twin_diag _ (fun P => ?_) P
    have e₂ : window π z (twin A.kernel A.kernel (cost (M.channel (x τ)) (N.channel (x τ)))) P P =
        window π z (fun P Q => cost (M.channel (x τ)) (N.channel (x τ)) P Q+
          twin (M.channel (x τ)) (N.channel (x τ)) (markCost R s.1) P Q) P P :=
      window_diag π (fun P => cost_first G G' A P) P
    rw [e₂,window_add,add_sub_cancel_left]
  have h₂ : (coins fun _ : Fin n × Fin J => q τ).expect (fun B => ∑ s, if B s then 0 else
      q'/(1-q τ)*twin (shown (marks R J) B).kernel (shown (marks R J) B).kernel
        (fun P Q => twin (marks R J s).kernel (marks R J s).kernel (F τ) P Q-F τ P Q) P P) =
      q'*∑ s, (coins fun _ : Fin n × Fin J => q τ).expect fun B => if B s then 0 else
        1/(1-q τ)*twin (shown (marks R J) B).kernel (shown (marks R J) B).kernel (Θ s.1) P P := by
    rw [expect_fintype_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← expect_mul_left]
    refine expect_congr _ fun B => ?_
    cases B s
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [twin_diag _ (hdiag s) P]
      ring
    · simp
  let Φ := fun i : Fin n => twin U.kernel U.kernel
    (window π z (twin G.kernel G'.kernel (refAt π ref i)))
  have hpay (i : Fin n) (P Q : FiniteLaw (Labels n L)) :
      (1-q τ)*Φ i P Q+q τ*twin (R.atLabel (n := n) i).kernel (R.atLabel i).kernel (Φ i) P Q ≤
        c*Θ i P Q := by
    let A : Side (Labels n L) Z := R.atLabel i
    have e₁ : twin A.kernel A.kernel (Φ i) P Q = twin U.kernel U.kernel
        (window π z (twin G.kernel G'.kernel (twin A.kernel A.kernel (refAt π ref i)))) P Q := by
      change twin A.kernel A.kernel (twin U.kernel U.kernel _) P Q = _
      rw [twin_comm]
      congr 1
      funext P Q
      rw [twin_window π A A]
      congr 1
      funext P Q
      exact twin_comm _ _ _ _ _ _ _
    change _+q τ*twin A.kernel A.kernel (Φ i) P Q ≤ _
    rw [e₁]
    change (1-q τ)*twin U.kernel U.kernel _ P Q+_ ≤ c*twin U.kernel U.kernel
      (window π z (twin G.kernel G'.kernel (markCost R i))) P Q
    rw [inward G G',inward G G',inward G G',← window_mul,← window_mul,← window_add,← window_mul]
    refine window_mono π hz (fun P Q => ?_) P Q
    rw [← twin_mul,← twin_mul,← twin_add,← twin_mul]
    refine twin_mono _ _ _ _ fun P Q => ?_
    rw [← twin_mul,← twin_mul,← twin_add]
    exact hR i P Q
  have h₃ (s : Fin n × Fin J) : staged M π R J U (q τ) (x τ) (window π z (refAt π ref s.1)) P P ≤
      c*(coins fun _ : Fin n × Fin J => q τ).expect fun B => if B s then 0 else
        1/(1-q τ)*twin (shown (marks R J) B).kernel (shown (marks R J) B).kernel (Θ s.1) P P := by
    have e : staged M π R J U (q τ) (x τ) (window π z (refAt π ref s.1)) =
        averaged (marks R J) (fun _ => q τ) (Φ s.1) := by
      unfold staged
      congr 1
      funext P Q
      congr 1
      funext P Q
      exact twin_window π G G' _ P Q
    rw [e]
    exact switch_pay (marks R J) hq₀ s (hpay s.1) P P
  have h₄ : q'*∑ s : Fin n × Fin J, (coins fun _ : Fin n × Fin J => q τ).expect (fun B =>
      if B s then 0 else
        1/(1-q τ)*twin (shown (marks R J) B).kernel (shown (marks R J) B).kernel (Θ s.1) P P) ≤
      q'*(J/c)*∑ i, staged M π R J U (q τ) (x τ) (window π z (refAt π ref i)) P P := by
    have hsum : ∑ s : Fin n × Fin J, staged M π R J U (q τ) (x τ) (window π z (refAt π ref s.1)) P P =
        J*∑ i, staged M π R J U (q τ) (x τ) (window π z (refAt π ref i)) P P := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp
    have h₅ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₃ s
    rw [hsum,← Finset.mul_sum] at h₅
    have h₆ : (J/c)*∑ i, staged M π R J U (q τ) (x τ) (window π z (refAt π ref i)) P P ≤
        ∑ s : Fin n × Fin J, (coins fun _ : Fin n × Fin J => q τ).expect (fun B =>
          if B s then 0 else 1/(1-q τ)*twin (shown (marks R J) B).kernel
            (shown (marks R J) B).kernel (Θ s.1) P P) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀' hc).mpr h₅
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left h₆ hq'
  exact add_le_add h₁ (h₂.le.trans h₄)

end Split
end Visibility

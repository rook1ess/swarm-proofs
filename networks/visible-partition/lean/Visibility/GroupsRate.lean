module
public import Visibility.GroupsDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The pointwise inequality averaged over the data. -/

set_option linter.unusedSectionVars false

namespace Split
open SBM MarkFlow Twin Astra.Binary Leaf Walk
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C) {n : ℕ} {z d b : ℝ}

/-- A quantity of the first posterior can be computed inside one model. -/
theorem window_left (G : FiniteLaw (Labels n L) → ℝ) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun P _ => G P) P Q = window π z (fun _ Q => G Q) P P := rfl

theorem window_covs [NeZero n] (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels n L)) :
    window π z (fun _ Q => classDep π Q) P Q = 1/(n:ℝ)*window π z (fun _ Q => covSum π Q) P Q := by
  rw [← window_mul]
  congr 1
  funext P Q
  exact (covAt_sum π Q).symm

theorem window_first [NeZero n] (hz : z ∈ Set.Ioc (0:ℝ) (1/2)) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun P _ => classDep π P) P Q ≤ windowCap C := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [window_left,window_covs]
  have h := cov_window π hz (coarse π P) P P
  have h₀ : window π z (fun P' Q' => away π (coarse π P) Q'*apart π P' Q') P P = 0 := by
    have e : window π z (fun P' Q' => away π (coarse π P) Q'*apart π P' Q') P P =
        window π z (fun _ _ => 0) P P := window_diag π (fun R => by
      have : apart π R R = 0 := by simp [apart,gapSq]
      rw [this,mul_zero]) P
    rw [e,window_const,mul_zero]
  rw [h₀,add_zero] at h
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/(n:ℝ) by positivity)
  exact this.trans_eq (by field_simp)

theorem windowCap_pos : 0 < windowCap C := by
  have := scale_pos C
  have := pinCap_pos (C := C)
  unfold windowCap
  positivity

theorem window_second [NeZero n] (hz : z ∈ Set.Ioc (0:ℝ) (1/2)) {ref : Msg C → Msg C → ℝ}
    {ε δ : ℝ} (hδ : 0 ≤ δ) (V : Fin n → Msg C) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun _ Q => classDep π Q) P Q ≤ windowCap C*(1+δ*window π z (apart π) P Q+
      4*n*window π z (fun P' Q' => hit (fun P' => ¬Typical M π ref ε δ V P' Q') P') P Q) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [window_covs]
  have h := cov_window π hz V P Q
  have h₁ : window π z (fun P Q => away π V Q*apart π P Q) P Q ≤
      window π z (fun P' Q' => δ*n*apart π P' Q'+
        4*n^2*hit (fun P' => ¬Typical M π ref ε δ V P' Q') P') P Q := by
    refine window_mono π hz.1.le (fun P' Q' => ?_) P Q
    have n₁ := apart_nonneg π P' Q'
    have n₂ := away_nonneg π V Q'
    by_cases ht : Typical M π ref ε δ V P' Q'
    · have e : hit (fun P' => ¬Typical M π ref ε δ V P' Q') P' = 0 :=
        ite_eq_right (not_not.mpr ht)
      rw [e,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right ht.2.2 n₁
    · have e : hit (fun P' => ¬Typical M π ref ε δ V P' Q') P' = 1 := ite_eq_left ht
      rw [e,mul_one]
      have := mul_le_mul (away_cap π V Q') (apart_cap π P' Q') n₁ (by positivity)
      have : 0 ≤ δ*n*apart π P' Q' := by positivity
      nlinarith
  rw [window_add,window_mul π _ (apart π),window_mul π _
    (fun P' Q' => hit (fun P' => ¬Typical M π ref ε δ V P' Q') P')] at h₁
  have hc := windowCap_pos (C := C)
  have h₂ := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) hc.le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1/(n:ℝ) by positivity)
  exact h₃.trans_eq (by field_simp; ring)

def collectCap (I C : Type*) [Fintype I] [Fintype C] (z : ℝ) : ℝ :=
  Fintype.card I*Fintype.card C*(128/(scale C*z)^2)

theorem window_collect [NeZero n] (hz : z ∈ Set.Ioc (0:ℝ) (1/2)) {I : Type*} [Fintype I]
    [DecidableEq I] (cell : Msg C → I) (V : Fin n → Msg C) (P Q : FiniteLaw (Labels n L)) :
    window π z (collective π cell V) P Q ≤ collectCap I C z*(windowCost π z P Q+1) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := scale_pos C
  have hz₀ := hz.1
  have hk : 0 ≤ collectCap I C z := by unfold collectCap; positivity
  have h (r : ℝ) (hr : r ∈ Set.Icc (z/2) z) : thin π r (collective π cell V) P Q ≤
      collectCap I C z*(averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q+4) := by
    have hr₀ : r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2,hz.2]⟩
    have e : thin π r (collective π cell V) P Q = 1/(n:ℝ)*∑ l, ∑ c,
        thin π r (fun P Q => group (fun j => cell (V j)) (coarse π P) (coarse π Q) l c^2) P Q := by
      change thin π r (fun P Q => 1/(n:ℝ)*_) P Q = _
      rw [thin_mul π r _ fun P Q => ∑ l, ∑ c,
        group (fun j => cell (V j)) (coarse π P) (coarse π Q) l c^2,thin_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => thin_sum π _ r _ P Q
    rw [e]
    let K := averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q+4
    have hK : 0 ≤ K := add_nonneg (expect_nonneg _ fun B => cost_nonneg _ _ _ _) (by norm_num)
    have h₁ (l c) : thin π r (fun P Q =>
        group (fun j => cell (V j)) (coarse π P) (coarse π Q) l c^2) P Q ≤
        n*(128/(scale C*z)^2)*K := by
      apply (collect_bound π (fun j => cell (V j)) l c hr₀ P Q).trans
      refine mul_le_mul_of_nonneg_right ?_ hK
      have hp : (scale C*z)^2 ≤ 4*(scale C*r)^2 := by
        have : scale C*z ≤ 2*(scale C*r) := by nlinarith [hr.1]
        have h₀ : 0 ≤ scale C*z := by positivity
        nlinarith
      have hr' : 0 < scale C*r := mul_pos hs hr₀.1
      rw [show n*(128/(scale C*z)^2) = 128*n/(scale C*z)^2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h₂ := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h₁ l c
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1/(n:ℝ) by positivity)
    apply h₃.trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold collectCap
    change _ = Fintype.card I*Fintype.card C*(128/(scale C*z)^2)*K
    field_simp
  have hc := averagedCost_continuous π (n := n) P Q
  have hi : window π z (collective π cell V) P Q ≤ ∫ r in (z/2)..z,
      collectCap I C z*(averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q+4) :=
    intervalIntegral.integral_mono_on (by linarith) (thin_integrable π _ P Q _ _)
      ((continuous_const.mul (hc.add continuous_const)).intervalIntegrable _ _) h
  apply hi.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hk
  change windowCost π z P Q+_ ≤ _
  linarith [hz.2]

/-- The averaged form of the pointwise inequality, for fixed posteriors before
the thin layer. -/
theorem drift_window (hd : 0 < d) (hb : d ≤ b) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ z ∈ Set.Ioc (0:ℝ) (1/2), ∃ B : ℝ, 0 < B ∧
      ∀ ref : Msg C → Msg C → ℝ, (∀ u v, 0 ≤ ref u v) →
      ∀ {n : ℕ} [NeZero n] (P Q : FiniteLaw (Labels n L)),
        window π z (pairKL M (M.flatten π)) P Q ≤ (1+κ/4)*window π z (refs π ref) P Q+
          2*a*window π z (apart π) P Q+
          B*(windowCost π z P Q+1+window π z (fun P _ => hiddenPart M π P) P Q+
            n*window π z (fun P' Q' =>
              hit (fun P' => ¬Typical M π ref ε δ (coarse π Q) P' Q') P') P Q) := by
  obtain ⟨I,_,_,cell,ε,δ₀,A,hε,hδ₀,hA,h⟩ := drift_point M π hd hb hm hw hκ ha
  have hW := windowCap_pos (C := C)
  let δ := min δ₀ (a/(A*windowCap C))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨ε,δ,hε,hδ,fun z hz => ?_⟩
  have hk : 0 ≤ collectCap I C z := by
    have := scale_pos C
    unfold collectCap
    positivity
  refine ⟨A*(collectCap I C z+4*windowCap C+1),by positivity,?_⟩
  intro ref hr n _ P Q
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let H : Pair (Labels n L) := fun P' Q' =>
    hit (fun P' => ¬Typical M π ref ε δ (coarse π Q) P' Q') P'
  have hH (P' Q') : 0 ≤ H P' Q' := by
    change 0 ≤ hit _ _
    unfold hit
    split <;> norm_num
  have h₁ : window π z (pairKL M (M.flatten π)) P Q ≤ window π z (fun P' Q' =>
      (1+κ/4)*refs π ref P' Q'+(a*apart π P' Q'+A*(collective π cell (coarse π Q) P' Q'+
        (hiddenPart M π P'+(classDep π P'+(classDep π Q'+n*H P' Q')))))) P Q :=
    window_mono π hz.1.le (fun P' Q' =>
      (h ref hr δ (min_le_left _ _) (coarse π Q) P' Q').trans_eq (by ring)) P Q
  rw [window_add,window_mul π _ (refs π ref),window_add,window_mul π _ (apart π),
    window_mul π A (fun P' Q' => collective π cell (coarse π Q) P' Q'+
      (hiddenPart M π P'+(classDep π P'+(classDep π Q'+n*H P' Q')))),window_add,
    window_add π (fun P' _ => hiddenPart M π P'),window_add π (fun P' _ => classDep π P'),
    window_add π (fun _ Q' => classDep π Q'),window_mul π (n:ℝ) H] at h₁
  have c₁ := window_collect π hz cell (coarse π Q) P Q
  have c₂ := window_first π hz P Q
  have c₃ := window_second M π hz (ref := ref) (ε := ε) hδ.le (coarse π Q) P Q
  change _ ≤ windowCap C*(1+δ*window π z (apart π) P Q+4*n*window π z H P Q) at c₃
  have n₁ : 0 ≤ window π z (apart π) P Q := window_nonneg π hz.1.le (apart_nonneg π) P Q
  have n₂ : 0 ≤ window π z H P Q := window_nonneg π hz.1.le hH P Q
  have n₃ : 0 ≤ window π z (fun P _ => hiddenPart M π P) P Q :=
    window_nonneg π hz.1.le (fun P _ => hiddenPart_nonneg M π P) P Q
  have n₄ : 0 ≤ windowCost π z P Q := intervalIntegral.integral_nonneg (by linarith [hz.1])
    fun r _ => expect_nonneg _ fun B => cost_nonneg _ _ _ _
  have c₄ : A*(windowCap C*(δ*window π z (apart π) P Q)) ≤ a*window π z (apart π) P Q := by
    have h₂ : A*windowCap C*δ ≤ a := by
      apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      field_simp
    calc
      _ = A*windowCap C*δ*window π z (apart π) P Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ n₁
  have c₅ := mul_le_mul_of_nonneg_left (add_le_add c₁ (add_le_add
    (le_refl (window π z (fun P _ => hiddenPart M π P) P Q)) (add_le_add c₂
      (add_le_add c₃ (le_refl ((n:ℝ)*window π z H P Q)))))) hA.le
  change _ ≤ _+A*(collectCap I C z+4*windowCap C+1)*(windowCost π z P Q+1+
    window π z (fun P _ => hiddenPart M π P) P Q+n*window π z H P Q)
  have m₁ := mul_nonneg hW.le n₄
  have m₂ := mul_nonneg hW.le n₃
  have m₃ := mul_nonneg hk n₃
  have m₄ := mul_nonneg hk (mul_nonneg hn.le n₂)
  have e : A*(collectCap I C z+4*windowCap C+1)*(windowCost π z P Q+1+
      window π z (fun P _ => hiddenPart M π P) P Q+n*window π z H P Q)-
      (A*(collectCap I C z*(windowCost π z P Q+1)+
        (window π z (fun P _ => hiddenPart M π P) P Q+(windowCap C+
          (windowCap C*(1+δ*window π z (apart π) P Q+4*n*window π z H P Q)+
            n*window π z H P Q))))-A*(windowCap C*(δ*window π z (apart π) P Q))) =
      A*(4*(windowCap C*windowCost π z P Q)+2*windowCap C+windowCost π z P Q+1+
        collectCap I C z*window π z (fun P _ => hiddenPart M π P) P Q+
        4*(windowCap C*window π z (fun P _ => hiddenPart M π P) P Q)+
        collectCap I C z*(n*window π z H P Q)) := by ring
  have e₀ : 0 ≤ A*(4*(windowCap C*windowCost π z P Q)+2*windowCap C+windowCost π z P Q+1+
        collectCap I C z*window π z (fun P _ => hiddenPart M π P) P Q+
        4*(windowCap C*window π z (fun P _ => hiddenPart M π P) P Q)+
        collectCap I C z*(n*window π z H P Q)) := by positivity
  linarith

end Split
end Visibility

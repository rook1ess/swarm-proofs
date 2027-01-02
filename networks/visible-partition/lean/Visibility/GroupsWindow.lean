module
public import Visibility.GroupsPins
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A thin layer of noisy class labels, averaged over its thickness. The
average of the covariances over a window of thicknesses is bounded. -/

set_option linter.unusedSectionVars false

namespace Split
open SBM MarkFlow Twin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (π : Grouping L C) {n : ℕ} {r z : ℝ}

/-- Every vertex shows a noisy copy of its class with probability `r`. -/
def thin (r : ℝ) (F : Pair (Labels n L)) : Pair (Labels n L) :=
  averaged (fun j : Fin n => pin π j) (fun _ => r) F

theorem thin_mono (r : ℝ) {F G : Pair (Labels n L)} (h : ∀ P Q, F P Q ≤ G P Q)
    (P Q : FiniteLaw (Labels n L)) : thin π r F P Q ≤ thin π r G P Q :=
  expect_mono _ fun _ => twin_mono _ _ _ _ h

theorem thin_add (r : ℝ) (F G : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun P Q => F P Q+G P Q) P Q = thin π r F P Q+thin π r G P Q := by
  simp only [thin,averaged,twin_add,expect_add]

theorem thin_mul (r c : ℝ) (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun P Q => c*F P Q) P Q = c*thin π r F P Q := by
  simp only [thin,averaged,twin_mul,expect_mul_left]

theorem thin_const (r c : ℝ) (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun _ _ => c) P Q = c := by
  simp only [thin,averaged,twin_const,expect_const]

theorem thin_nonneg (r : ℝ) {F : Pair (Labels n L)} (h : ∀ P Q, 0 ≤ F P Q)
    (P Q : FiniteLaw (Labels n L)) : 0 ≤ thin π r F P Q :=
  expect_nonneg _ fun _ => twin_nonneg _ _ _ _ h

theorem thin_sum {I : Type*} (s : Finset I) (r : ℝ) (F : I → Pair (Labels n L))
    (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun P Q => ∑ i ∈ s, F i P Q) P Q = ∑ i ∈ s, thin π r (F i) P Q := by
  simp only [thin,averaged,twin_sum,expect_sum]

theorem coin_continuous (b : Bool) : Continuous fun r : ℝ => (coin (1*r)).weight b := by
  have hc : Continuous fun r : ℝ => clip (1*r) := by
    unfold clip
    fun_prop
  cases b
  · exact continuous_const.sub hc
  · exact hc

theorem thin_continuous (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    Continuous fun r => thin π r F P Q := by
  apply continuous_finsetSum
  intro B _
  refine Continuous.mul ?_ continuous_const
  change Continuous fun r : ℝ => ∏ j, (coin (1*r)).weight (B j)
  exact continuous_finsetProd _ fun j _ => coin_continuous (B j)

/-- The rate at which a functional grows with the thickness. -/
def thinRate (r : ℝ) (F : Pair (Labels n L)) : Pair (Labels n L) := fun P Q =>
  (coins fun _ : Fin n => r).expect fun B => ∑ i, if B i then 0 else
    1/(1-r)*twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
      (fun P Q => twin (pin π i).kernel (pin π i).kernel F P Q-F P Q) P Q

theorem thin_deriv (hr : r ∈ Set.Ioo (0:ℝ) 1) (F : Pair (Labels n L))
    (P Q : FiniteLaw (Labels n L)) :
    HasDerivAt (fun r => thin π r F P Q) (thinRate π r F P Q) r := by
  have h := averaged_deriv (H := fun j : Fin n => pin π j) (p := fun r _ => r) (v := fun _ => 1)
    (F := fun _ => F) (F' := fun _ _ => 0) (fun _ => hr) (fun _ => hasDerivAt_id' r)
    (fun P Q => hasDerivAt_const r _) P Q
  refine h.congr_deriv ?_
  have h₀ : averaged (fun j : Fin n => pin π j) (fun _ => r) (fun _ _ => 0) P Q = 0 :=
    thin_const π r 0 P Q
  rw [h₀,zero_add]
  rfl

def covSum (Q : FiniteLaw (Labels n L)) : ℝ := ∑ j, covAt π Q j

/-- Total squared distance between the two class posteriors. -/
def apart (P Q : FiniteLaw (Labels n L)) : ℝ :=
  ∑ j, gapSq (coarse π P j) (coarse π Q j)

theorem apart_nonneg (P Q : FiniteLaw (Labels n L)) : 0 ≤ apart π P Q :=
  Finset.sum_nonneg fun _ _ => gapSq_nonneg _ _

def pinCap (C : Type*) [Fintype C] : ℝ := 1+8*(1+Fintype.card C)

theorem pinCap_pos : 0 < pinCap C := by unfold pinCap; positivity

/-- At least a fixed share of the covariances belongs to vertices not yet pinned. -/
theorem thin_free (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) (P Q : FiniteLaw (Labels n L)) :
    thin π r (fun _ Q => covSum π Q) P Q ≤
      pinCap C*(coins fun _ : Fin n => r).expect fun B => ∑ j, if B j then 0 else
        twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
          (fun _ Q => covAt π Q j) P Q := by
  have hr' : ∀ _ : Fin n, r ∈ Set.Ioo (0:ℝ) 1 := fun _ => ⟨hr.1,by linarith [hr.2]⟩
  have hq : r/(1-r) ≤ 1 := (div_le_one (by linarith [hr.2])).mpr (by linarith [hr.2])
  have hq₀ : 0 ≤ r/(1-r) := div_nonneg hr.1.le (by linarith [hr.2])
  have e := thin_sum π Finset.univ r (fun (j : Fin n) (_ Q : FiniteLaw (Labels n L)) =>
    covAt π Q j) P Q
  change thin π r (fun _ Q => covSum π Q) P Q = _ at e
  rw [e,← expect_mul_left]
  have hs : (coins fun _ : Fin n => r).expect (fun B => pinCap C*∑ j, if B j then 0 else
      twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
        (fun _ Q => covAt π Q j) P Q) = ∑ j, (coins fun _ : Fin n => r).expect fun B =>
      pinCap C*if B j then 0 else
        twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
          (fun _ Q => covAt π Q j) P Q := by
    rw [← expect_fintype_sum]
    exact expect_congr _ fun B => Finset.mul_sum _ _ _
  rw [hs]
  refine Finset.sum_le_sum fun j _ => ?_
  change (coins fun _ : Fin n => r).expect _ ≤ _
  rw [coins_off hr' j]
  refine expect_mono _ fun B => ?_
  cases hB : B j
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [shown_toggle (fun j => pin π j) hB]
    let T := twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
      (fun _ Q => covAt π Q j) P Q
    have hT : 0 ≤ T := twin_nonneg _ _ _ _ fun _ Q => covAt_nonneg π Q j
    have h : twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel
        (twin (pin π j).kernel (pin π j).kernel fun _ Q => covAt π Q j) P Q ≤
        8*(1+Fintype.card C)*T := by
      rw [← twin_mul]
      refine twin_mono _ _ _ _ fun P Q => ?_
      exact (expect_mono _ fun y => covAt_after π Q j y).trans_eq (expect_const _ _)
    have hc : (0:ℝ) ≤ 8*(1+Fintype.card C) := by positivity
    have := mul_le_mul hq h (twin_nonneg _ _ _ _ fun P Q => twin_nonneg _ _ _ _
      fun _ Q => covAt_nonneg π Q j) zero_le_one
    change T+_ ≤ pinCap C*T
    unfold pinCap
    linarith
  · simp

theorem rate_lower (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) (V : Fin n → Msg C)
    (P Q : FiniteLaw (Labels n L)) :
    scale C/(8*pinCap C)*thin π r (fun _ Q => covSum π Q) P Q ≤
      thinRate π r (fun _ Q => away π V Q) P Q+
        16*scale C*thin π r (fun P Q => away π V Q*apart π P Q) P Q := by
  have hs := scale_pos C
  have hc := pinCap_pos (C := C)
  have h₁ := mul_le_mul_of_nonneg_left (thin_free π hr P Q)
    (show 0 ≤ scale C/(8*pinCap C) by positivity)
  apply h₁.trans
  rw [← mul_assoc,show scale C/(8*pinCap C)*pinCap C = scale C/8 by field_simp,
    ← expect_mul_left,thinRate,thin,averaged,← expect_mul_left,← expect_add]
  refine expect_mono _ fun B => ?_
  have hq₁ : 1 ≤ 1/(1-r) := (le_div_iff₀ (by linarith [hr.2])).mpr (by linarith [hr.1])
  have hq₂ : 1/(1-r) ≤ 2 := (div_le_iff₀ (by linarith [hr.2])).mpr (by linarith [hr.2])
  let T := fun F : Pair (Labels n L) =>
    twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel F P Q
  have hg : T (fun P Q => away π V Q*apart π P Q) =
      ∑ j, T (fun P Q => away π V Q*gapSq (coarse π P j) (coarse π Q j)) := by
    change twin _ _ _ _ _ = ∑ j, twin _ _ _ _ _
    rw [← twin_sum]
    simp only [apart,Finset.mul_sum]
  change scale C/8*∑ j, (if B j then 0 else T (fun _ Q => covAt π Q j)) ≤
    ∑ i, (if B i then 0 else 1/(1-r)*T (fun P Q => twin (pin π i).kernel (pin π i).kernel
      (fun _ Q => away π V Q) P Q-away π V Q))+16*scale C*T (fun P Q => away π V Q*apart π P Q)
  rw [hg,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hn : 0 ≤ T (fun P Q => away π V Q*gapSq (coarse π P j) (coarse π Q j)) :=
    twin_nonneg _ _ _ _ fun P Q => mul_nonneg (away_nonneg π V Q) (gapSq_nonneg _ _)
  cases hB : B j
  · simp only [Bool.false_eq_true,↓reduceIte]
    have hp : scale C/8*T (fun _ Q => covAt π Q j) ≤
        T (fun P Q => twin (pin π j).kernel (pin π j).kernel
          (fun _ Q => away π V Q) P Q-away π V Q)+
        8*scale C*T (fun P Q => away π V Q*gapSq (coarse π P j) (coarse π Q j)) := by
      change scale C/8*twin _ _ _ _ _ ≤ twin _ _ _ _ _+8*scale C*twin _ _ _ _ _
      rw [← twin_mul,← twin_mul,← twin_add]
      exact twin_mono _ _ _ _ fun P Q => pin_gain π V P Q j
    have hk : 0 ≤ T (fun _ Q => covAt π Q j) :=
      twin_nonneg _ _ _ _ fun _ Q => covAt_nonneg π Q j
    have hx : 0 ≤ scale C/8*T (fun _ Q => covAt π Q j) := by positivity
    have m₁ := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hq₁)
    have m₂ := mul_le_mul_of_nonneg_right hq₁ hx
    have m₃ := mul_le_mul_of_nonneg_right hq₂
      (show 0 ≤ 8*scale C*T (fun P Q => away π V Q*gapSq (coarse π P j) (coarse π Q j)) by
        positivity)
    linarith
  · simp only [↓reduceIte,mul_zero,zero_add]
    positivity

theorem gap_cap (u v : Msg C) : gapSq u v ≤ 2 := by
  have h (w : Msg C) (c : C) : w.val c^2 ≤ w.val c := by
    have h₁ := w.property.1 c
    have h₂ := Finset.single_le_sum (fun e _ => w.property.1 e) (Finset.mem_univ c)
    rw [w.property.2] at h₂
    nlinarith
  have hs : gapSq u v ≤ ∑ c, (u.val c+v.val c) := Finset.sum_le_sum fun c _ => by
    nlinarith [h u c,h v c,mul_nonneg (u.property.1 c) (v.property.1 c)]
  rw [Finset.sum_add_distrib,u.property.2,v.property.2] at hs
  linarith

theorem away_cap (V : Fin n → Msg C) (Q : FiniteLaw (Labels n L)) : away π V Q ≤ 2*n := by
  apply (Finset.sum_le_sum fun i _ => gap_cap _ _).trans_eq
  simp [mul_comm]

/-- The average over the thicknesses between `z/2` and `z`. -/
def window (z : ℝ) (F : Pair (Labels n L)) : Pair (Labels n L) := fun P Q =>
  ∫ r in (z/2)..z, thin π r F P Q

theorem thin_integrable (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) (a b : ℝ) :
    IntervalIntegrable (fun r => thin π r F P Q) MeasureTheory.volume a b :=
  (thin_continuous π F P Q).intervalIntegrable _ _

theorem window_add (F G : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun P Q => F P Q+G P Q) P Q = window π z F P Q+window π z G P Q := by
  simp only [window,thin_add]
  exact intervalIntegral.integral_add (thin_integrable π F P Q _ _) (thin_integrable π G P Q _ _)

theorem window_mul (c : ℝ) (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun P Q => c*F P Q) P Q = c*window π z F P Q := by
  simp only [window,thin_mul]
  exact intervalIntegral.integral_const_mul _ _

theorem window_mono (hz : 0 ≤ z) {F G : Pair (Labels n L)} (h : ∀ P Q, F P Q ≤ G P Q)
    (P Q : FiniteLaw (Labels n L)) : window π z F P Q ≤ window π z G P Q :=
  intervalIntegral.integral_mono_on (by linarith) (thin_integrable π F P Q _ _)
    (thin_integrable π G P Q _ _) fun r _ => thin_mono π r h P Q

theorem window_const (c : ℝ) (P Q : FiniteLaw (Labels n L)) :
    window π z (fun _ _ => c) P Q = z/2*c := by
  simp only [window,thin_const,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem window_nonneg (hz : 0 ≤ z) {F : Pair (Labels n L)} (h : ∀ P Q, 0 ≤ F P Q)
    (P Q : FiniteLaw (Labels n L)) : 0 ≤ window π z F P Q :=
  intervalIntegral.integral_nonneg (by linarith) fun r _ => thin_nonneg π r h P Q

def windowCap (C : Type*) [Fintype C] : ℝ := 128*pinCap C/scale C

/-- The total covariance in a window of thicknesses. -/
theorem cov_window (hz : z ∈ Set.Ioc (0:ℝ) (1/2)) (V : Fin n → Msg C)
    (P Q : FiniteLaw (Labels n L)) :
    window π z (fun _ Q => covSum π Q) P Q ≤ windowCap C*
      (n+window π z (fun P Q => away π V Q*apart π P Q) P Q) := by
  have hs := scale_pos C
  have hc := pinCap_pos (C := C)
  have hs₁ : scale C ≤ 1 := by
    have := scale_total (C := C)
    have hq : (0:ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
    nlinarith
  have hz' : z/2 ≤ z := by linarith [hz.1]
  let F : Pair (Labels n L) := fun P Q => scale C/(8*pinCap C)*covSum π Q+
    (-(16*scale C))*(away π V Q*apart π P Q)
  have hF (r : ℝ) : thin π r F P Q = scale C/(8*pinCap C)*thin π r (fun _ Q => covSum π Q) P Q+
      (-(16*scale C))*thin π r (fun P Q => away π V Q*apart π P Q) P Q := by
    change thin π r (fun P Q => _+_) P Q = _
    rw [thin_add,thin_mul π r _ fun _ Q => covSum π Q,
      thin_mul π r _ fun P Q => away π V Q*apart π P Q]
  have hi : window π z F P Q ≤ _ := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hz'
    (thin_continuous π (fun _ Q => away π V Q) P Q).continuousOn
    (fun r hr => (thin_deriv π ⟨by linarith [hr.1,hz.1],by linarith [hr.2,hz.2]⟩ _ P Q).hasDerivWithinAt)
    ((thin_continuous π F P Q).integrableOn_Icc) (fun r hr => by
      have := rate_lower π (r := r) ⟨by linarith [hr.1,hz.1],by linarith [hr.2,hz.2]⟩ V P Q
      rw [hF]
      linarith)
  have hl : window π z F P Q = scale C/(8*pinCap C)*window π z (fun _ Q => covSum π Q) P Q+
      (-(16*scale C))*window π z (fun P Q => away π V Q*apart π P Q) P Q := by
    change window π z (fun P Q => _+_) P Q = _
    rw [window_add,window_mul π _ fun _ Q => covSum π Q,
      window_mul π _ fun P Q => away π V Q*apart π P Q]
  rw [hl] at hi
  have h₁ : thin π z (fun _ Q => away π V Q) P Q ≤ 2*n :=
    (thin_mono π z (fun _ Q => away_cap π V Q) P Q).trans_eq (thin_const π z _ P Q)
  have h₂ : 0 ≤ thin π (z/2) (fun _ Q => away π V Q) P Q :=
    thin_nonneg π _ (fun _ Q => away_nonneg π V Q) P Q
  have hw : 0 ≤ window π z (fun P Q => away π V Q*apart π P Q) P Q :=
    window_nonneg π hz.1.le (fun P Q => mul_nonneg (away_nonneg π V Q) (apart_nonneg π P Q)) P Q
  have h₃ : scale C/(8*pinCap C)*window π z (fun _ Q => covSum π Q) P Q ≤
      2*n+16*scale C*window π z (fun P Q => away π V Q*apart π P Q) P Q := by linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 8*pinCap C/scale C by positivity)
  have e₁ : 8*pinCap C/scale C*(scale C/(8*pinCap C)*window π z (fun _ Q => covSum π Q) P Q) =
      window π z (fun _ Q => covSum π Q) P Q := by field_simp
  rw [e₁] at h₄
  apply h₄.trans
  have e₂ : 8*pinCap C/scale C*(2*n+16*scale C*window π z
      (fun P Q => away π V Q*apart π P Q) P Q) =
      pinCap C/scale C*(16*n)+pinCap C/scale C*(128*(scale C*window π z
        (fun P Q => away π V Q*apart π P Q) P Q)) := by ring
  have e₃ : windowCap C*(n+window π z (fun P Q => away π V Q*apart π P Q) P Q) =
      pinCap C/scale C*(128*n)+pinCap C/scale C*(128*window π z
        (fun P Q => away π V Q*apart π P Q) P Q) := by unfold windowCap; ring
  rw [e₂,e₃]
  have hk : 0 ≤ pinCap C/scale C := by positivity
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hk
  · exact mul_le_mul_of_nonneg_left (by nlinarith) hk

end Split
end Visibility

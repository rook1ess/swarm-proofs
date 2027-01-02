module
public import Visibility.RateRemove

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The four local functionals used in the recursion for the hidden part. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ}

omit [DecidableEq L] in
theorem inner_root (μ : Law L) : inner M π μ ≤ Real.sqrt (inner₂ M π μ) :=
  Real.le_sqrt_of_sq_le (inner_sq M π μ)

omit [DecidableEq L] in
theorem Mild.mono {K K' r : ℝ} {f : Msg L → ℝ} (h : Mild M π K r f) (hr : 0 ≤ r)
    (hk : K ≤ K') : Mild M π K' r f :=
  ⟨fun u => (h.1 u).trans (mul_le_mul_of_nonneg_right hk (by positivity)),fun u v =>
    (h.2 u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (add_nonneg (add_nonneg (rough_nonneg M π v) hr) (dist_nonneg' u v))) (dist_nonneg' u v))⟩

theorem Local.mono {K K' : ℝ} {Φ : Law L → C(Msg L,ℝ)} (h : Local M π K Φ) (hk : K ≤ K') :
    Local M π K' Φ where
  mild μ := (h.mild μ).mono (Real.sqrt_nonneg _) hk
  move Q P u := (h.move Q P u).trans (mul_le_mul_of_nonneg_right hk
    (add_nonneg (mul_nonneg (add_nonneg (rough_nonneg M π u) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (gapSize_pos Q P).le))

omit [DecidableEq L] in
/-- A bounded function with a small Lipschitz constant. -/
theorem soft_mild {f : C(Msg L,ℝ)} {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hr₂ : r ≤ 2)
    (h : Soft (k*r^2) f) : Mild M π (2*k) r f := by
  constructor
  · intro u
    apply (h.1 u).trans
    nlinarith only [mul_nonneg hk (sq_nonneg r),mul_nonneg hk (sq_nonneg (rough M π u))]
  · intro u v
    have hD := dist_nonneg' u v
    have hv := rough_nonneg M π v
    apply (h.2 u v).trans
    apply mul_le_mul_of_nonneg_right _ hD
    have h₁ : r^2 ≤ 2*r := by nlinarith only [hr,hr₂]
    calc
      k*r^2 ≤ k*(2*r) := mul_le_mul_of_nonneg_left h₁ hk
      _ ≤ 2*k*(rough M π v+r+distance₁ u v) := by
        nlinarith only [mul_nonneg hk hv,mul_nonneg hk hD]

section moves
variable {n : ℕ} [NeZero n] (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L))

theorem gap_inverse : 1/((n:ℝ)+1) ≤ gapSize Q P ∧ 1/((n:ℝ)+1) ≤ Real.sqrt (gapSize Q P) := by
  have h₀ : 0 ≤ 1/((n:ℝ)+1) := by positivity
  have h₁ : 1/((n:ℝ)+1) ≤ gapSize Q P := le_add_of_nonneg_left (shiftSq_nonneg Q P)
  have h₂ : 1/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨h₁,Real.le_sqrt_of_sq_le (le_trans ?_ h₁)⟩
  nlinarith only [h₀,h₂]

theorem gap_shift : (uniform (Fin n)).expect (fun i =>
    distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)) ≤ Real.sqrt (gapSize Q P) := by
  apply Real.le_sqrt_of_sq_le
  apply (sq_expect_le_expect_sq _ _).trans
  exact le_add_of_nonneg_right (by positivity)

/-- The mean over the vertices after one more vertex. -/
theorem emp_shift {f : Msg L → ℝ} (hf : Continuous f) {r : ℝ} (hr : ∀ u, |f u| ≤ r)
    {g : Fin n → ℝ} (hg : ∀ i, |f (SBM.vertex i.succ P)-f (SBM.vertex i Q)| ≤ g i) :
    |∫ u, f u ∂(emp P).toMeasure-∫ u, f u ∂(emp Q).toMeasure| ≤
      (uniform (Fin n)).expect g+2*r/((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [emp_mean P hf,emp_mean Q hf]
  let a := (uniform (Fin n)).expect fun i => f (SBM.vertex i.succ P)
  have h₁ : (uniform (Fin (n+1))).expect (fun i => f (SBM.vertex i P))-a =
      (f (SBM.vertex 0 P)-a)/((n:ℝ)+1) := by
    unfold a
    simp only [expect_uniform,Fintype.card_fin,Nat.cast_succ]
    rw [Fin.sum_univ_succ]
    field_simp
    ring
  have h₂ : |a| ≤ r := (abs_expect_sum _ _).trans
    ((expect_mono _ fun i => hr _).trans_eq (expect_const _ _))
  have h₃ : |(uniform (Fin (n+1))).expect (fun i => f (SBM.vertex i P))-a| ≤ 2*r/((n:ℝ)+1) := by
    rw [h₁,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [abs_sub (f (SBM.vertex 0 P)) a,hr (SBM.vertex 0 P)]
  have h₄ : |a-(uniform (Fin n)).expect (fun i => f (SBM.vertex i Q))| ≤
      (uniform (Fin n)).expect g := by
    unfold a
    rw [← expect_sub]
    exact (abs_expect_sum _ _).trans (expect_mono _ hg)
  linarith [abs_sub_le ((uniform (Fin (n+1))).expect fun i => f (SBM.vertex i P)) a
    ((uniform (Fin n)).expect fun i => f (SBM.vertex i Q))]

theorem emp_lip {f : Msg L → ℝ} {k r : ℝ} (hk : 0 ≤ k) (hr₀ : 0 ≤ r) (hr : ∀ u, |f u| ≤ r)
    (hl : ∀ u v, |f u-f v| ≤ k*distance₁ u v) :
    |∫ u, f u ∂(emp P).toMeasure-∫ u, f u ∂(emp Q).toMeasure| ≤
      (k+2*r)*Real.sqrt (gapSize Q P) := by
  apply (emp_shift Q P (lip_cont hl) hr fun i => hl _ _).trans
  have h₁ := mul_le_mul_of_nonneg_left (gap_shift Q P) hk
  have h₂ := mul_le_mul_of_nonneg_left (gap_inverse Q P).2 (by positivity : 0 ≤ 2*r)
  have h₃ : 2*r/((n:ℝ)+1) = 2*r*(1/((n:ℝ)+1)) := by ring
  rw [expect_mul_left,h₃]
  linarith

end moves

omit [DecidableEq L] in
/-- The value with one hidden child is Lipschitz in the child. -/
theorem child_lip (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (x v w : Msg L) :
    |(∑ c, hide M π v.val c*coef M π ψ c x v)-∑ c, hide M π w.val c*coef M π ψ c x w| ≤
      (8*b+8*b^2/d)*K*distance₁ v w := by
  obtain ⟨c,-⟩ := SBM.some_pos x
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hD := dist_nonneg' v w
  rw [← Finset.sum_sub_distrib]
  have he (c : L) : hide M π v.val c*coef M π ψ c x v-hide M π w.val c*coef M π ψ c x w =
      (hide M π v.val c-hide M π w.val c)*coef M π ψ c x v+
        hide M π w.val c*(coef M π ψ c x v-coef M π ψ c x w) := by ring
  simp only [he]
  rw [Finset.sum_add_distrib]
  apply (abs_add_le _ _).trans
  have h₁ := one_sum (hide_lip (M := M) (π := π) v w)
    (fun c => coef_abs (π := π) hw hK h c x v) (by positivity)
  have h₂ := one_sum ((hide_rough (M := M) (π := π) w).le.trans (rough_le M π w))
    (fun c => coef_near (π := π) hd hw hK h c x x v w)
    (mul_nonneg (by positivity) (add_nonneg (dist_nonneg' x x) hD))
  rw [dist_self',zero_add] at h₂
  apply (add_le_add h₁ h₂).trans_eq
  ring

/-- Products of two linear functionals of the hidden part. -/
theorem local_linear (hM : Margins M d b ρ) (hK : 0 ≤ K) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ ψ χ : L → C(Msg L,ℝ), (∀ a, Soft K (ψ a)) → (∀ a, Soft K (χ a)) →
      Local M π J (fun μ => (∫ u, lin M π χ u ∂μ.toMeasure) • lin M π ψ) ∧
      Local M π J (fun μ => (∫ u, lin M π χ u ∂μ.toMeasure) • linMean M π ψ μ) := by
  have hd := hM.low
  have hw := hM.kernel
  have hb : 0 < b := hd.trans_le hM.order
  let c₁ := 2*b+4*b^2/d
  have hc₁ : 0 < c₁ := by unfold c₁;positivity
  let e := 24*b+8*b^2/d
  have he : 0 < e := by unfold e;positivity
  refine ⟨K^2*(4+2*c₁+8*c₁+e+8*e),by positivity,?_⟩
  intro ψ χ hψ hχ
  have hS (μ : Law L) : |∫ u, lin M π χ u ∂μ.toMeasure| ≤ K*Real.sqrt (inner₂ M π μ) := by
    have h := rough_integral (M := M) (π := π) μ (lin M π χ).continuous (r := K) (s := 0)
      (fun v => by simpa using lin_abs hK hχ v)
    rw [zero_mul,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (inner_root μ) hK)
  have hS' {n : ℕ} [NeZero n] (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
      |∫ u, lin M π χ u ∂(emp P).toMeasure-∫ u, lin M π χ u ∂(emp Q).toMeasure| ≤
        8*K*Real.sqrt (gapSize Q P) := by
    have h := emp_lip Q P (f := lin M π χ) (k := 4*K) (r := 2*K) (by positivity) (by positivity)
      (fun u => (lin_abs hK hχ u).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (rough_le M π u) hK)) (lin_lip hK hχ)
    exact h.trans_eq (by ring)
  constructor
  · apply Local.mono (K := K^2*(4+8)) _ (by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      have h₁ : 1 ≤ b := hM.high
      have h₃ : 0 ≤ 8*b^2/d := by positivity
      have h₂ : 24 ≤ e := by
        unfold e
        linarith
      linarith)
    constructor
    · intro μ
      let r := Real.sqrt (inner₂ M π μ)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      constructor
      · intro u
        have hu := rough_nonneg M π u
        rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
        apply (mul_le_mul (hS μ) (lin_abs hK hψ u) (abs_nonneg _) (by positivity)).trans
        change K*r*(K*rough M π u) ≤ K^2*(4+8)*(rough M π u^2+r^2)
        nlinarith only [mul_nonneg (sq_nonneg K) (sq_nonneg (rough M π u-r)),
          mul_nonneg (sq_nonneg K) (sq_nonneg (rough M π u)),mul_nonneg (sq_nonneg K) (sq_nonneg r)]
      · intro u v
        have hD := dist_nonneg' u v
        have hv := rough_nonneg M π v
        rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
          abs_mul]
        apply (mul_le_mul (hS μ) (lin_lip hK hψ u v) (abs_nonneg _) (by positivity)).trans
        rw [show K*r*(4*K*distance₁ u v) = K^2*(4*r)*distance₁ u v by ring]
        apply mul_le_mul_of_nonneg_right _ hD
        nlinarith only [mul_nonneg (sq_nonneg K) hr,mul_nonneg (sq_nonneg K) hD,
          mul_nonneg (sq_nonneg K) hv]
    · intro n _ Q P u
      let g := Real.sqrt (gapSize Q P)
      have hg : 0 ≤ g := Real.sqrt_nonneg _
      have hu := rough_nonneg M π u
      rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,← sub_mul,
        abs_mul]
      apply (mul_le_mul (hS' Q P) (lin_abs hK hψ u) (abs_nonneg _) (by positivity)).trans
      have hm := Real.sqrt_nonneg (inner₂ M π (emp Q))
      have hG := (gapSize_pos Q P).le
      change 8*K*g*(K*rough M π u) ≤ K^2*(4+8)*((rough M π u+Real.sqrt (inner₂ M π (emp Q)))*g+
        gapSize Q P)
      have h₁ := mul_nonneg (sq_nonneg K) (mul_nonneg hu hg)
      have h₂ := mul_nonneg (sq_nonneg K) (mul_nonneg hm hg)
      have h₃ := mul_nonneg (sq_nonneg K) hG
      linarith
  · apply Local.mono (K := K^2*(2*c₁+8*c₁+e+8*e)) _ (by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      linarith)
    have hN (μ : Law L) (u : Msg L) : |linMean M π ψ μ u| ≤ c₁*K*Real.sqrt (inner₂ M π μ) :=
      ((linMean_soft (π := π) hd hw hK hψ μ).1 u).trans
        (mul_le_mul_of_nonneg_left (inner_root μ) (by positivity))
    have hN' {n : ℕ} [NeZero n] (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L))
        (u : Msg L) : |linMean M π ψ (emp P) u-linMean M π ψ (emp Q) u| ≤
          e*K*Real.sqrt (gapSize Q P) := by
      rw [linMean_apply,linMean_apply]
      have h := emp_lip Q P (f := fun v => ∑ c, hide M π v.val c*coef M π ψ c u v)
        (k := (8*b+8*b^2/d)*K) (r := 4*b*K) (by positivity) (by positivity) (fun v => by
          have h₁ := one_sum ((hide_rough (M := M) (π := π) v).le.trans (rough_le M π v))
            (fun c => coef_abs (π := π) hw hK hψ c u v) (by positivity)
          linarith) (child_lip (π := π) hd hw hK hψ u)
      apply h.trans
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold e
      nlinarith only [mul_nonneg hb.le hK]
    constructor
    · intro μ
      let r := Real.sqrt (inner₂ M π μ)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have h₁ : Soft (K^2*c₁*r^2) ((∫ u, lin M π χ u ∂μ.toMeasure) • linMean M π ψ μ) := by
        have h := linMean_soft (π := π) hd hw hK hψ μ
        have hm : (2*b+4*b^2/d)*K*inner M π μ ≤ c₁*K*r :=
          mul_le_mul_of_nonneg_left (inner_root μ) (by positivity)
        constructor
        · intro u
          rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
          exact (mul_le_mul (hS μ) (hN μ u) (abs_nonneg _) (by positivity)).trans_eq
            (by unfold r;ring)
        · intro u v
          have hD := dist_nonneg' u v
          rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
            abs_mul]
          refine (mul_le_mul (hS μ) ((h.2 u v).trans (mul_le_mul_of_nonneg_right hm hD))
            (abs_nonneg _) (by positivity)).trans_eq ?_
          unfold r
          ring
      refine (soft_mild (by positivity) hr (root_inner μ) h₁).mono hr ?_
      have := mul_nonneg (sq_nonneg K) (by positivity : 0 ≤ 8*c₁+e+8*e)
      linarith
    · intro n _ Q P u
      let g := Real.sqrt (gapSize Q P)
      let r := Real.sqrt (inner₂ M π (emp Q))
      have hg : 0 ≤ g := Real.sqrt_nonneg _
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hu := rough_nonneg M π u
      have hg₂ : g^2 = gapSize Q P := Real.sq_sqrt (gapSize_pos Q P).le
      let a := ∫ u, lin M π χ u ∂(emp P).toMeasure
      let a' := ∫ u, lin M π χ u ∂(emp Q).toMeasure
      let m := linMean M π ψ (emp P) u
      let m' := linMean M π ψ (emp Q) u
      have h₁ : |a-a'| ≤ 8*K*g := hS' Q P
      have h₂ : |m-m'| ≤ e*K*g := hN' Q P u
      have h₃ : |a'| ≤ K*r := hS _
      have h₄ : |m'| ≤ c₁*K*r := hN _ u
      have h₅ : |m| ≤ c₁*K*r+e*K*g := by
        have := abs_sub_abs_le_abs_sub m m'
        linarith
      change |a*m-a'*m'| ≤ _
      rw [show a*m-a'*m' = (a-a')*m+a'*(m-m') by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul h₁ h₅ (abs_nonneg _) (by positivity))
        (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity))).trans ?_
      change _ ≤ K^2*(2*c₁+8*c₁+e+8*e)*((rough M π u+r)*g+gapSize Q P)
      rw [← hg₂]
      have t₁ : 0 ≤ K^2*(2*c₁+8*c₁+e+8*e)*(rough M π u*g) := by positivity
      have t₂ : 0 ≤ K^2*(2*c₁+8*e)*(r*g) := by positivity
      have t₃ : 0 ≤ K^2*(2*c₁+8*c₁+e)*g^2 := by positivity
      linarith

end Inside
end Visibility

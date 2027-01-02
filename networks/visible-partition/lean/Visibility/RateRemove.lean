module
public import Visibility.RateTransfer
public import Visibility.ReceiveChallenge

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The mean of a local functional over the vertices, against the recursion at the
network without one vertex.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b ρ K : ℝ}

section gates
variable [Nonempty L] [DecidableEq L] {Y : Type v} [Fintype Y]

/-- A thin noisy layer changes the mean of a function by at most its thickness. -/
theorem gate_mean {δ : ℝ} (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (f : Msg L → ℝ) (u : Msg L) :
    (gate (noisy : Side L L) hδ).test f u = δ*(noisy : Side L L).test f u+(1-δ)*f u := by
  have h₁ (y : L) : (gate (noisy : Side L L) hδ).weight (.inl y) u =
      δ*(noisy : Side L L).weight y u := by
    unfold Side.weight linearTest
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  have h₂ (x : Unit) : (gate (noisy : Side L L) hδ).weight (.inr x) u = 1-δ := by
    unfold Side.weight linearTest
    change ∑ a, (1-δ)*u.val a = _
    rw [← Finset.mul_sum,u.property.2,mul_one]
  have h₃ (y : L) : (gate (noisy : Side L L) hδ).posterior (.inl y) u =
      (noisy : Side L L).posterior y u := by
    apply Subtype.ext
    funext a
    change δ*((noisy : Side L L).kernel a).weight y*u.val a/
      (gate (noisy : Side L L) hδ).weight (.inl y) u = _*u.val a/(noisy : Side L L).weight y u
    rw [h₁,mul_assoc,mul_div_mul_left _ _ hδ.1.ne']
  have h₄ (x : Unit) : (gate (noisy : Side L L) hδ).posterior (.inr x) u = u := by
    apply Subtype.ext
    funext a
    change (1-δ)*u.val a/(gate (noisy : Side L L) hδ).weight (.inr x) u = _
    rw [h₂,mul_div_cancel_left₀ _ (sub_pos.mpr hδ.2).ne']
  unfold Side.test
  rw [Fintype.sum_sum_type]
  simp only [h₁,h₂,h₃,h₄,Finset.univ_unique,Finset.sum_singleton,Finset.mul_sum,mul_assoc]

omit [Nonempty L] [DecidableEq L] in
theorem test_le (W : Side L Y) {f : Msg L → ℝ} {r : ℝ} (h : ∀ u, |f u| ≤ r) (u : Msg L) :
    |W.test f u| ≤ r := by
  unfold Side.test
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, W.weight y u*r := Finset.sum_le_sum fun y _ => by
      rw [abs_mul,abs_of_pos (W.weight_pos _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (W.weight_pos _ _).le
    _ = r := by rw [← Finset.sum_mul,W.total,one_mul]

theorem gate_value (W : Side L Y) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (f : C(Msg L,ℝ)) {r : ℝ}
    (h : ∀ u, |f u| ≤ r) (u : Msg L) :
    |(W.append (gate (noisy : Side L L) hδ)).kernelTest f u-W.kernelTest f u| ≤ 2*δ*r := by
  change |(W.append (gate (noisy : Side L L) hδ)).test f u-W.test f u| ≤ _
  rw [W.append_test]
  have hs : W.test ((gate (noisy : Side L L) hδ).test f) u-W.test f u =
      W.test (fun v => δ*((noisy : Side L L).test f v-f v)) u := by
    unfold Side.test
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := gate_mean hδ f (W.posterior y u)
    unfold Side.test at this
    rw [this]
    ring
  rw [hs]
  apply test_le
  intro v
  rw [abs_mul,abs_of_pos hδ.1]
  have h₁ := (abs_sub ((noisy : Side L L).test f v) (f v)).trans
    (add_le_add (test_le noisy h v) (h v))
  calc
    _ ≤ δ*(r+r) := mul_le_mul_of_nonneg_left h₁ hδ.1.le
    _ = _ := by ring

end gates

variable [DecidableEq L] {n : ℕ} [NeZero n] {Y : Type v} [Fintype Y]

omit [NeZero n] in
theorem receive_value (V : Side L Y) {t : ℝ} (sm : Astra.Binary.Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :
    V.receive M t (fun P => f (SBM.vertex 0 P)) Q = M.rootTest t (V.kernelTest f) Q := by
  have h (y : Astra.Binary.Obs (Fin n)) :
      condition (V.atLabel 0).kernel (fun P => f (SBM.vertex 0 P)) (M.after t Q y) =
      V.kernelTest f (M.newRoot t Q y) := by
    rw [V.marked_value,SBM.vertex,M.after_root sm hu]
  unfold Side.receive SBM.inspectTest SBM.rootTest
  simp only [h]

omit [NeZero n] in
omit [DecidableEq L] in
theorem rootTest_close (t : ℝ) {f g : C(Msg L,ℝ)} {r : ℝ} (h : ∀ u, |f u-g u| ≤ r)
    (Q : FiniteLaw (Labels n L)) : |M.rootTest t f Q-M.rootTest t g Q| ≤ r := by
  unfold SBM.rootTest
  rw [← expect_sub]
  exact (abs_expect_sum _ _).trans ((expect_mono _ fun y => h _).trans_eq (expect_const _ _))

/-- A functional of a message and the empirical law that is small where the
hidden part is small, and moves little when the law moves little. -/
structure Local (M : SBM L) (π : Grouping L C) (K : ℝ) (Φ : Law L → C(Msg L,ℝ)) : Prop where
  mild : ∀ μ, Mild M π K (Real.sqrt (inner₂ M π μ)) (Φ μ)
  move : ∀ {n : ℕ} [NeZero n] (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L))
    (u : Msg L), |Φ (emp P) u-Φ (emp Q) u| ≤
      K*((rough M π u+Real.sqrt (inner₂ M π (emp Q)))*Real.sqrt (gapSize Q P)+gapSize Q P)

omit [DecidableEq L] in
theorem inner₂_le (μ : Law L) : inner₂ M π μ ≤ 4 := by
  have h := integral_mono (μ := μ.toMeasure) (compact_int ((rough_cont M π).pow 2))
    (integrable_const (4:ℝ)) (fun u => by
      have h₁ := pow_le_pow_left₀ (rough_nonneg M π u) (rough_le M π u) 2
      change rough M π u^2 ≤ 4
      linarith)
  simpa [inner₂] using h

omit [DecidableEq L] in
theorem root_inner (μ : Law L) : Real.sqrt (inner₂ M π μ) ≤ 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq two_pos.le]]
  exact Real.sqrt_le_sqrt (inner₂_le μ)

/-- The error of moving the law, split into small and large parts. -/
theorem move_young {ε a c S : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hS : 0 ≤ S) :
    K*((a+Real.sqrt c)*Real.sqrt S+S) ≤ ε*(a^2+c)+(K+K^2/(2*ε))*S := by
  have h₁ := Real.sq_sqrt hc
  have h₂ := Real.sq_sqrt hS
  let x := Real.sqrt c
  let σ := Real.sqrt S
  have h₃ : K*((a+x)*σ) ≤ ε/2*(a+x)^2+K^2/(2*ε)*σ^2 := by
    have h : ε/2*(a+x)^2+K^2/(2*ε)*σ^2-K*((a+x)*σ) = (ε*(a+x)-K*σ)^2/(2*ε) := by
      field_simp
      ring
    have : 0 ≤ (ε*(a+x)-K*σ)^2/(2*ε) := by positivity
    linarith
  have h₄ : ε/2*(a+x)^2 ≤ ε*(a^2+x^2) := by
    nlinarith only [mul_nonneg hε.le (sq_nonneg (a-x))]
  change x^2 = c at h₁
  change σ^2 = S at h₂
  rw [h₁] at h₄
  rw [h₂] at h₃
  change K*((a+x)*σ+S) ≤ _
  linarith

variable [Nonempty L]

omit [NeZero n] in
/-- Remove one vertex from the mean of a local functional. -/
theorem transfer (he : M.Equitable π) (hM : Margins M d b ρ) {T : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1)
        (Φ : Law L → C(Msg L,ℝ)), W.Coarse π → Local M π K Φ →
        let V := W.append (gate (noisy : Side L L) hδ)
        |V.fullEval M (n := n+1) t (fun P => ∫ u, Φ (emp P) u ∂(emp P).toMeasure)-
          V.fullEval M (n := n) (oldDensity n t) (fun Q =>
            M.bpValue (oldDensity n t) (emp Q) (W.kernelTest (Φ (emp Q))))| ≤
        ε*V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))+
          B*(1/n+V.meanDependence M t (n+1)+δ) := by
  let e := ε/13
  have he₀ : 0 < e := by unfold e;positivity
  obtain ⟨B₁,hB₁,h₁⟩ := removal_errors.{u,max u v} hM hT
  obtain ⟨B₂,hB₂,h₂⟩ := refined_birth.{u,v} he hM.low hM.order hM.high hM.kernel hM.floor hM.prior T
    hK he₀
  let c₂ := K+K^2/(2*e)
  have hc₂ : 0 ≤ c₂ := by unfold c₂;positivity
  refine ⟨(24*e+c₂+B₂)*B₁+16*K,by positivity,?_⟩
  filter_upwards [h₁] with n hn _ t ht Y _ W δ hδ Φ hW hΦ
  obtain ⟨sm,hr,hsT,h₃⟩ := hn t ht
  intro V
  let s := oldDensity n t
  obtain ⟨h₄,h₅⟩ := h₃ V
  have hu (a i : L) := (hM.kernel a i).2
  let D := V.meanDependence M t (n+1)
  let X := V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))
  let S := grown V M (n := n) s gapSize
  let m := V.fullEval M (n := n) s (fun Q => inner₂ M π (emp Q))
  have hS : 0 ≤ S := by
    have h := grown_mono (M := M) (n := n) V s (F := fun _ _ => 0) (G := gapSize)
      fun Q P => (gapSize_pos Q P).le
    rwa [grown_left,V.full_const] at h
  have hg (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
      shiftSq Q P ≤ gapSize Q P := le_add_of_nonneg_right (by positivity)
  have hm : m ≤ 4*X+8*S := by
    have h := grown_mono (M := M) (n := n) V s (F := fun Q _ => inner₂ M π (emp Q))
      (G := fun Q P => 4*inner₂ M π (emp P)+8*gapSize Q P)
      fun Q P => (inner_shift Q P).trans (add_le_add le_rfl (by linarith [hg Q P]))
    rw [grown_left,grown_add,grown_mul,grown_mul,grown_right V sm hu] at h
    exact h
  have hX : grown V M (n := n) s (fun _ P => rough M π (SBM.vertex 0 P)^2) = X := by
    rw [grown_right V sm hu]
    have h := V.full_mean M t (n := n+1) (fun u _ => rough M π u^2) 0
    rw [h]
    unfold X inner₂
    congr 1
    funext P
    exact (emp_mean P (f := fun u => rough M π u^2) ((rough_cont M π).pow 2)).symm
  have t₁ : V.fullEval M (n := n+1) t (fun P => ∫ u, Φ (emp P) u ∂(emp P).toMeasure) =
      grown V M (n := n) s (fun _ P => Φ (emp P) (SBM.vertex 0 P)) := by
    rw [grown_right V sm hu]
    have h := V.full_mean M t (n := n+1) (fun u μ => Φ μ u) 0
    rw [h]
    congr 1
    funext P
    exact emp_mean P (Φ (emp P)).continuous
  have t₂ : |grown V M (n := n) s (fun _ P => Φ (emp P) (SBM.vertex 0 P))-
      grown V M (n := n) s (fun Q P => Φ (emp Q) (SBM.vertex 0 P))| ≤ e*(X+m)+c₂*S := by
    have h := grown_close (M := M) (n := n) V s (F := fun _ P => Φ (emp P) (SBM.vertex 0 P))
      (G := fun Q P => Φ (emp Q) (SBM.vertex 0 P))
      (H := fun Q P => e*(rough M π (SBM.vertex 0 P)^2+inner₂ M π (emp Q))+c₂*gapSize Q P)
      fun Q P => (hΦ.move Q P _).trans (move_young he₀ (inner₂_nonneg M π _)
        (gapSize_pos Q P).le)
    rw [grown_add,grown_mul,grown_add,grown_mul,hX,grown_left] at h
    exact h
  have t₃ : grown V M (n := n) s (fun Q P => Φ (emp Q) (SBM.vertex 0 P)) =
      V.fullEval M (n := n) s (fun Q => M.rootTest s (V.kernelTest (Φ (emp Q))) Q) := by
    unfold grown
    congr 1
    funext Q
    exact receive_value V sm hu (Φ (emp Q)) Q
  have t₄ : |V.fullEval M (n := n) s (fun Q => M.rootTest s (V.kernelTest (Φ (emp Q))) Q)-
      V.fullEval M (n := n) s (fun Q => M.bpValue s (emp Q) (W.kernelTest (Φ (emp Q))))| ≤
      16*K*δ+(2*e*m+B₂*V.fullEval M (n := n) s (Side.postBudget M s b)) := by
    have h := full_close (M := M) (n := n) V s
      (F := fun Q => M.rootTest s (V.kernelTest (Φ (emp Q))) Q)
      (G := fun Q => M.bpValue s (emp Q) (W.kernelTest (Φ (emp Q))))
      (H := fun Q => 16*K*δ+(2*e*inner₂ M π (emp Q)+B₂*Side.postBudget M s b Q)) fun Q => by
        have hm₀ := inner₂_nonneg M π (emp Q)
        have hq := Real.sq_sqrt hm₀
        have hb (u : Msg L) : |Φ (emp Q) u| ≤ K*8 := by
          apply ((hΦ.mild (emp Q)).1 u).trans
          apply mul_le_mul_of_nonneg_left _ hK
          rw [hq]
          have h₆ := pow_le_pow_left₀ (rough_nonneg M π u) (rough_le M π u) 2
          linarith [inner₂_le (M := M) (π := π) (emp Q)]
        have h₇ := rootTest_close (M := M) s (gate_value W hδ (Φ (emp Q)) hb) Q
        have h₈ := h₂ n s _ Q W (Φ (emp Q)) sm hr hsT hW (Real.sqrt_nonneg _)
          (root_inner (emp Q)) (hΦ.mild (emp Q))
        rw [hq] at h₈
        refine (abs_sub_le _ _ _).trans ((add_le_add h₇ h₈).trans (le_of_eq ?_))
        ring
    rw [V.full_add,V.full_const,V.full_add,V.full_mul,V.full_mul] at h
    exact h
  rw [t₁]
  refine (abs_sub_le _ _ _).trans ((add_le_add t₂ (t₃ ▸ t₄)).trans ?_)
  have hx : 0 ≤ 1/(n:ℝ)+D := add_nonneg (by positivity) (dependence_nonneg V t)
  have h₆ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*e)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 24*e+c₂)
  have h₈ := mul_le_mul_of_nonneg_left h₄ hB₂
  have h₉ : 0 ≤ ((24*e+c₂+B₂)*B₁)*δ := mul_nonneg (by positivity) hδ.1.le
  have h₁₀ : 0 ≤ 16*K*(1/(n:ℝ)+D) := by positivity
  have h₁₁ : 13*e = ε := by unfold e;ring
  change _ ≤ ε*X+((24*e+c₂+B₂)*B₁+16*K)*(1/n+D+δ)
  rw [← h₁₁]
  change (24*e+c₂)*S ≤ (24*e+c₂)*(B₁*(1/n+D)) at h₇
  change B₂*V.fullEval M (n := n) s (Side.postBudget M s b) ≤ B₂*(B₁*(1/n+D)) at h₈
  linarith

end Inside
end Visibility

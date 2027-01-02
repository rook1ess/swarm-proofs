module
public import Visibility.RateRecur

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The recursion for the mean of a quadratic function of the hidden part. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v w
variable {L C : Type u} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ}

/-- The two mixed terms of a star, split into small and large parts. -/
theorem mixed_split {I : Type*} (S : Finset I) (z : I → ℝ) {m q e : ℝ}
    (he : 0 < e) (h : m^2 ≤ q) :
    m*((∑ i ∈ S, |z i|)+e*m+q) ≤ 3*e*q+(4*e)⁻¹*q^2+S.card*(4*e)⁻¹*∑ i ∈ S, z i^2 := by
  have h₁ : (∑ i ∈ S, |z i|)^2 ≤ S.card*∑ i ∈ S, z i^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => |z i|)
    simpa only [sq_abs] using h
  let x := ∑ i ∈ S, |z i|
  have h₂ : m*x ≤ e*q+(4*e)⁻¹*x^2 := by
    have h₃ : e*m^2+(4*e)⁻¹*x^2-m*x = (2*e*m-x)^2/(4*e) := by
      field_simp
      ring
    have h₄ : 0 ≤ (2*e*m-x)^2/(4*e) := by positivity
    have h₅ := mul_le_mul_of_nonneg_left h he.le
    linarith
  have h₃ := cubic_split (x := m) he h
  have h₄ : (4*e)⁻¹*x^2 ≤ (4*e)⁻¹*(S.card*∑ i ∈ S, z i^2) :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h he.le
  have h₆ : q^2/(4*e) = (4*e)⁻¹*q^2 := by rw [div_eq_inv_mul]
  rw [h₆] at h₃
  change m*(x+e*m+q) ≤ _
  linarith

/-- Collect the error terms of one step. -/
theorem step_collect {ε T j e₁ e₂ g k B₁ B₃ C₃ A A₂ Z S x D δ : ℝ} (hT : 0 ≤ T) (hj : 0 ≤ j)
    (he₂ : 0 ≤ e₂) (hg : 0 ≤ g) (hk : 0 ≤ k) (hB₁ : 0 ≤ B₁) (hB₃ : 0 ≤ B₃) (hC₃ : 0 ≤ C₃)
    (hA : 0 ≤ A) (hA₂ : 0 ≤ A₂) (hZ : 0 ≤ Z) (hx : 0 ≤ x) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hS : S ≤ B₃*(x+D)) (h₁ : (1+T)*e₁ = ε/2) (h₂ : j*e₂ ≤ ε/24) :
    e₁*A+B₁*(x+D+δ)+j*(3*e₂*(4*A+8*S)+g*(32*A₂+512*S)+k*g*(2*Z+k*(128*S)))+
      (T*(e₁*A+B₁*(x+D+δ))+T*x*C₃) ≤
    ε*A+((1+T)*B₁+j*((24*e₂+512*g+k*g*(128*k))*B₃+32*g+2*(k*g))+T*C₃)*(x+D+δ+A₂+Z) := by
  let c := 24*e₂+512*g+k*g*(128*k)
  have hc : 0 ≤ c := by unfold c;positivity
  have g₁ : (1+T)*(e₁*A) = ε/2*A := by rw [← mul_assoc,h₁]
  have g₂ : j*(3*e₂*(4*A)) ≤ ε/2*A := by
    calc
      _ = j*e₂*(12*A) := by ring
      _ ≤ ε/24*(12*A) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by ring
  have g₃ : j*(c*S) ≤ j*(c*(B₃*(x+D))) := by gcongr
  have g₄ : j*(3*e₂*(4*A+8*S)+g*(32*A₂+512*S)+k*g*(2*Z+k*(128*S))) =
      j*(3*e₂*(4*A))+j*(c*S)+j*(32*g*A₂)+j*(2*(k*g)*Z) := by
    unfold c
    ring
  have g₅ : 0 ≤ (1+T)*B₁*(A₂+Z) := by positivity
  have g₆ : 0 ≤ j*(c*B₃)*(δ+A₂+Z) := by positivity
  have g₇ : 0 ≤ j*(32*g)*(x+D+δ+Z) := by positivity
  have g₈ : 0 ≤ T*C₃*(D+δ+A₂+Z) := by positivity
  have g₉ : 0 ≤ j*(2*(k*g))*(x+D+δ+A₂) := by positivity
  rw [g₄]
  change _ ≤ ε*A+((1+T)*B₁+j*(c*B₃+32*g+2*(k*g))+T*C₃)*(x+D+δ+A₂+Z)
  linarith

theorem step_finish {X₁ X₂ Y₁ Y₂ E R s t T x C₃ : ℝ} (t₁ : |X₁-Y₁| ≤ E) (t₂ : |X₂-Y₂| ≤ E)
    (t₃ : |Y₁-s*Y₂| ≤ R) (t₄ : |X₂| ≤ C₃) (t₅ : |s-t| ≤ T*x) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hx : 0 ≤ x) : |X₁-t*X₂| ≤ E+R+(T*E+T*x*C₃) := by
  have hT : 0 ≤ T := hs.trans hsT
  rw [show X₁-t*X₂ = X₁-Y₁+(Y₁-s*Y₂)+(s*(Y₂-X₂)+(s-t)*X₂) by ring]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add t₁ t₃) ?_)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_sub_comm Y₂]
  exact add_le_add (mul_le_mul hsT t₂ (abs_nonneg _) hT)
    (mul_le_mul t₅ t₄ (abs_nonneg _) (by positivity))

/-- The step at the old network. -/
theorem quad_old {n : ℕ} [NeZero n] {Y : Type v} {Y' : Type w} [Fintype Y] [Fintype Y'] (W : Side L Y')
    (V : Side L Y) {t : ℝ} (sm : Astra.Binary.Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) {j e : ℝ} (hj : 0 ≤ j) (he : 0 < e)
    (N : Finset (L → C(Msg L,ℝ))) (hN : ∀ χ ∈ N, ∀ a, Soft 1 (χ a)) (φ : L → L → C(Msg L,ℝ))
    (h : ∀ Q : FiniteLaw (Labels n L),
      |M.bpValue (oldDensity n t) (emp Q) (W.kernelTest (quad M π φ))-
        oldDensity n t*M.bpValue (oldDensity n t) (emp Q)
          (W.kernelTest (quadMean M π φ (emp Q)))| ≤
        j*(inner M π (emp Q)*((∑ χ ∈ N, |∫ u, lin M π χ u ∂(emp Q).toMeasure|)+
          e*inner M π (emp Q)+inner₂ M π (emp Q)))) :
    |V.fullEval M (n := n) (oldDensity n t) (fun Q =>
        M.bpValue (oldDensity n t) (emp Q) (W.kernelTest (quad M π φ)))-
      oldDensity n t*V.fullEval M (n := n) (oldDensity n t) (fun Q =>
        M.bpValue (oldDensity n t) (emp Q) (W.kernelTest (quadMean M π φ (emp Q))))| ≤
      j*(3*e*(4*V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))+
            8*grown V M (n := n) (oldDensity n t) gapSize)+
        (4*e)⁻¹*(32*V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P)^2)+
            512*grown V M (n := n) (oldDensity n t) gapSize)+
        N.card*(4*e)⁻¹*(2*(∑ χ ∈ N, V.fullEval M (n := n+1) t
            (fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)^2))+
          N.card*(128*grown V M (n := n) (oldDensity n t) gapSize))) := by
  let s := oldDensity n t
  let g := (4*e)⁻¹
  have hg : 0 < g := by unfold g;positivity
  rw [← V.full_mul M s s]
  have h₁ := full_close (M := M) (n := n) V s
    (F := fun Q => M.bpValue s (emp Q) (W.kernelTest (quad M π φ)))
    (G := fun Q => s*M.bpValue s (emp Q) (W.kernelTest (quadMean M π φ (emp Q))))
    (H := fun Q => j*(3*e*inner₂ M π (emp Q)+g*inner₂ M π (emp Q)^2+
      N.card*g*∑ χ ∈ N, (∫ u, lin M π χ u ∂(emp Q).toMeasure)^2)) fun Q =>
      (h Q).trans (mul_le_mul_of_nonneg_left (mixed_split N
        (fun χ => ∫ u, lin M π χ u ∂(emp Q).toMeasure) he
        (inner_sq M π (emp Q))) hj)
  apply h₁.trans
  rw [V.full_mul,V.full_add,V.full_add,V.full_mul,V.full_mul,V.full_mul]
  apply mul_le_mul_of_nonneg_left _ hj
  have h₂ : V.fullEval M (n := n) s
      (fun Q => ∑ χ ∈ N, (∫ u, lin M π χ u ∂(emp Q).toMeasure)^2) =
      ∑ χ ∈ N, V.fullEval M (n := n) s
        (fun Q => (∫ u, lin M π χ u ∂(emp Q).toMeasure)^2) := by
    unfold Side.fullEval condition
    simp only [expect_sum]
  rw [h₂]
  have h₃ : ∑ χ ∈ N, V.fullEval M (n := n) s
        (fun Q => (∫ u, lin M π χ u ∂(emp Q).toMeasure)^2) ≤
      2*(∑ χ ∈ N, V.fullEval M (n := n+1) t
        (fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)^2))+
      N.card*(128*grown V M (n := n) s gapSize) := by
    apply (Finset.sum_le_sum fun χ hχ => old_bound V sm hu (old_linear (hN χ hχ))).trans_eq
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (old_bound V sm hu old_first) (by positivity))
    (mul_le_mul_of_nonneg_left (old_bound V sm hu old_second) hg.le))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))

/-- The mean over the vertices after one insertion is bounded. -/
theorem quadMean_mean {n : ℕ} [NeZero n] {Y : Type v} [Fintype Y] (V : Side L Y) (t : ℝ)
    (hM : Margins M d b ρ) (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)} (hφ : ∀ a e, Soft K (φ a e)) :
    |V.fullEval M (n := n) t (fun P => ∫ u, quadMean M π φ (emp P) u ∂(emp P).toMeasure)| ≤
      stepCost d b*K*4 := by
  have hd := hM.low
  have hb : 0 < b := hd.trans_le hM.order
  have h := full_close (M := M) (n := n) V t
    (F := fun P => ∫ u, quadMean M π φ (emp P) u ∂(emp P).toMeasure)
    (G := fun _ => 0) (H := fun _ => stepCost d b*K*4) fun P => by
      rw [sub_zero]
      have h₆ := norm_integral_le_of_norm_le_const (μ := (emp P).toMeasure)
        (f := fun u => quadMean M π φ (emp P) u) (C := stepCost d b*K*4)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]
          have h₇ := (quadMean_soft (π := π) hd hM.kernel hK hφ (emp P)).1 u
          rw [stepCost_eq] at h₇
          exact h₇.trans (mul_le_mul_of_nonneg_left (inner₂_le _)
            (by unfold stepCost;positivity)))
      simpa using h₆
  rwa [V.full_const,V.full_const,sub_zero] at h

theorem density_gap {n : ℕ} (hn : 0 < n) {t T : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) T) :
    |oldDensity n t-t| ≤ T*(1/n) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ := ht.1
  rw [abs_sub_comm,old_gap,abs_of_nonneg (by positivity)]
  calc
    t/((n:ℝ)+1) ≤ T/n := div_le_div₀ (ht.1.le.trans ht.2) ht.2 hn' (by linarith)
    _ = _ := by ring

variable [Nonempty L]

/-- The recursion for the mean of a quadratic function. Finitely many linear
functionals account for the vertices with two hidden children. -/
theorem quad_recur (he : M.Equitable π) (hM : Margins M d b ρ) {T : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (L → C(Msg L,ℝ))) (B : ℝ), (∀ χ ∈ S, ∀ a, Soft 1 (χ a)) ∧ 0 ≤ B ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1)
        (φ : L → L → C(Msg L,ℝ)), W.Coarse π → (∀ a e, Soft K (φ a e)) →
        let V := W.append (gate (noisy : Side L L) hδ)
        |V.fullEval M (n := n+1) t (fun P => ∫ u, quad M π φ u ∂(emp P).toMeasure)-
          t*V.fullEval M (n := n+1) t
            (fun P => ∫ u, quadMean M π φ (emp P) u ∂(emp P).toMeasure)| ≤
        ε*V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))+
          B*(1/n+V.meanDependence M t (n+1)+δ+
            V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P)^2)+
            ∑ χ ∈ S, V.fullEval M (n := n+1) t
              (fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)^2)) := by
  have hd := hM.low
  have hw := hM.kernel
  have hb : 0 < b := hd.trans_le hM.order
  obtain ⟨J,hJ,hL⟩ := local_quad (π := π) hM hK
  obtain ⟨J₂,hJ₂,hS⟩ := quad_star.{u,v} he hd hM.order hM.high hw T
  let e₁ := ε/(2*(1+T))
  have he₁ : 0 < e₁ := by unfold e₁;positivity
  let e₂ := ε/(24*(J₂*K+1))
  have he₂ : 0 < e₂ := by unfold e₂;positivity
  obtain ⟨N,hN,hnet⟩ := linear_net M π he₂
  obtain ⟨B₁,hB₁,h₁⟩ := transfer.{u,v} he hM hT hJ he₁
  obtain ⟨B₃,hB₃,h₃⟩ := removal_errors.{u,max u v} hM hT
  let C₃ := stepCost d b*K*4
  have hC₃ : 0 ≤ C₃ := by unfold C₃ stepCost;positivity
  let g := (4*e₂)⁻¹
  have hg : 0 < g := by unfold g;positivity
  let k : ℝ := N.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have g₁ : (1+T)*e₁ = ε/2 := by
    unfold e₁
    field_simp
  have g₂ : J₂*K*e₂ ≤ ε/24 := by
    unfold e₂
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(by positivity : 0 ≤ ε*24)]
  refine ⟨N,(1+T)*B₁+J₂*K*((24*e₂+512*g+k*g*(128*k))*B₃+32*g+2*(k*g))+T*C₃,hN,by positivity,?_⟩
  filter_upwards [h₁,h₃,eventually_gt_atTop 0] with n hn₁ hn₃ hn₀ _ t ht Y _ W δ hδ φ hW hφ
  intro V
  obtain ⟨sm,hr,hsT,hn₃⟩ := hn₃ t ht
  have hu (a i : L) := (hw a i).2
  obtain ⟨hl₁,hl₂⟩ := hL φ hφ
  have hnn (F : Eval (Labels (n+1) L)) (hF : ∀ P, 0 ≤ F P) : 0 ≤ V.fullEval M t F := by
    have h := V.full_mono M t (n := n+1) (F := fun _ => 0) hF
    rwa [V.full_const] at h
  have t₁ := hn₁ t ht W δ hδ _ hW hl₁
  have t₂ := hn₁ t ht W δ hδ _ hW hl₂
  have t₃ := quad_old W V sm hu (mul_nonneg hJ₂ hK) he₂ N hN φ
    fun Q => hS K _ _ φ (emp Q) W hK hφ hr.le hsT hW (hnet (emp Q))
  have t₄ := quadMean_mean (n := n+1) V t (π := π) hM hK hφ
  exact (step_finish t₁ t₂ t₃ t₄ (density_gap hn₀ ht) hr.le hsT (by positivity)).trans
    (step_collect hT.le (mul_nonneg hJ₂ hK) he₂.le hg.le hk hB₁ hB₃ hC₃
      (hnn _ fun P => inner₂_nonneg M π (emp P)) (hnn _ fun P => sq_nonneg (inner₂ M π (emp P)))
      (Finset.sum_nonneg fun χ _ => hnn _ fun P => sq_nonneg (∫ u, lin M π χ u ∂(emp P).toMeasure))
      (by positivity) (dependence_nonneg V t) hδ.1.le (hn₃ V).2 g₁ g₂)

end Inside
end Visibility

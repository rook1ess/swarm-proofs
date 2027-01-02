module
public import Visibility.RateNet

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The recursion for the mean of a linear or quadratic function of the hidden part
over the vertices of a finite network.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ}

section old
variable {n : ℕ} [NeZero n] {Y : Type v} [Fintype Y]

/-- Compare a functional of the old network with one of the new network. -/
theorem old_bound (V : Side L Y) {t : ℝ} (sm : Astra.Binary.Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) {F : FiniteLaw (Labels n L) → ℝ}
    {G : FiniteLaw (Labels (n+1) L) → ℝ} {a c : ℝ}
    (h : ∀ Q P, F Q ≤ a*G P+c*gapSize Q P) :
    V.fullEval M (oldDensity n t) F ≤
      a*V.fullEval M t G+c*grown V M (n := n) (oldDensity n t) gapSize := by
  have hh := grown_mono (M := M) (n := n) V (oldDensity n t) (F := fun Q _ => F Q)
    (G := fun Q P => a*G P+c*gapSize Q P) h
  rw [grown_left,grown_add,grown_mul,grown_mul,grown_right V sm hu] at hh
  exact hh

theorem old_first (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    inner₂ M π (emp Q) ≤ 4*inner₂ M π (emp P)+8*gapSize Q P := by
  have h : shiftSq Q P ≤ gapSize Q P := le_add_of_nonneg_right (by positivity)
  linarith [inner_shift (M := M) (π := π) Q P]

theorem old_second (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    inner₂ M π (emp Q)^2 ≤ 32*inner₂ M π (emp P)^2+512*gapSize Q P := by
  have h₀ := shiftSq_nonneg Q P
  have h₁ := shiftSq_le Q P
  have h₂ := inner_shift (M := M) (π := π) Q P
  have h₃ := inner₂_nonneg M π (emp Q)
  have h₄ := pow_le_pow_left₀ h₃ h₂ 2
  have h₅ : shiftSq Q P^2 ≤ 4*shiftSq Q P := by nlinarith only [h₀,h₁]
  have h₆ : shiftSq Q P ≤ gapSize Q P := le_add_of_nonneg_right (by positivity)
  nlinarith only [h₄,h₅,h₆,sq_nonneg (4*inner₂ M π (emp P)-8*shiftSq Q P)]

theorem old_linear {χ : L → C(Msg L,ℝ)} (hχ : ∀ a, Soft 1 (χ a))
    (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    (∫ u, lin M π χ u ∂(emp Q).toMeasure)^2 ≤
      2*(∫ u, lin M π χ u ∂(emp P).toMeasure)^2+128*gapSize Q P := by
  have h := emp_lip Q P (f := lin M π χ) (k := 4) (r := 2) (by norm_num) (by norm_num)
    (fun u => (lin_abs zero_le_one hχ u).trans (by
      rw [one_mul]
      exact rough_le M π u)) (fun u v => by simpa using lin_lip zero_le_one hχ u v)
  have hg := Real.sq_sqrt (gapSize_pos Q P).le
  let x := ∫ u, lin M π χ u ∂(emp P).toMeasure
  let y := ∫ u, lin M π χ u ∂(emp Q).toMeasure
  have h₁ : (x-y)^2 ≤ 64*gapSize Q P := by
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,hg] at h₂
    exact h₂.trans_eq (by norm_num)
  change y^2 ≤ 2*x^2+_
  nlinarith only [h₁,sq_nonneg (2*x-y)]

end old

/-- Products of a size and its square, split into small and large parts. -/
theorem cubic_split {x y e : ℝ} (he : 0 < e) (h : x^2 ≤ y) :
    x*y ≤ e*y+y^2/(4*e) := by
  have h₁ : e*x^2+y^2/(4*e)-x*y = (2*e*x-y)^2/(4*e) := by
    field_simp
    ring
  have h₂ : 0 ≤ (2*e*x-y)^2/(4*e) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left h he.le
  linarith

omit [DecidableEq L] in
theorem scaled_mean (c : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) :
    ∫ u, (c • f) u ∂μ.toMeasure = c*∫ u, f u ∂μ.toMeasure :=
  integral_const_mul c fun u => f u

variable [Nonempty L]

/-- The recursion for products of linear functionals. -/
theorem lin_recur (he : M.Equitable π) (hM : Margins M d b ρ) {T : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1)
        (ψ χ : L → C(Msg L,ℝ)), W.Coarse π → (∀ a, Soft K (ψ a)) → (∀ a, Soft K (χ a)) →
        let V := W.append (gate (noisy : Side L L) hδ)
        |V.fullEval M (n := n+1) t (fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
            ∫ u, lin M π ψ u ∂(emp P).toMeasure)-
          t*V.fullEval M (n := n+1) t (fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
            ∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure)| ≤
        ε*V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))+
          B*(1/n+V.meanDependence M t (n+1)+δ+
            V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P)^2)) := by
  have hd := hM.low
  have hw := hM.kernel
  have hb : 0 < b := hd.trans_le hM.order
  obtain ⟨J,hJ,hL⟩ := local_linear (π := π) hM hK
  obtain ⟨J₂,hJ₂,hS⟩ := lin_star.{u,v} he hd hM.order hM.high hw T
  let e₁ := ε/(2*(1+T))
  have he₁ : 0 < e₁ := by unfold e₁;positivity
  let e₂ := ε/(8*(J₂*K^2+1))
  have he₂ : 0 < e₂ := by unfold e₂;positivity
  obtain ⟨B₁,hB₁,h₁⟩ := transfer.{u,v} he hM hT hJ he₁
  obtain ⟨B₃,hB₃,h₃⟩ := removal_errors.{u,max u v} hM hT
  let C₃ := K*2*((2*b+4*b^2/d)*K*2)
  have hC₃ : 0 ≤ C₃ := by unfold C₃;positivity
  refine ⟨(1+T)*B₁+J₂*K^2*((8*e₂+128/e₂)*B₃+8/e₂)+T*C₃,by positivity,?_⟩
  filter_upwards [h₁,h₃,eventually_gt_atTop 0] with n hn₁ hn₃ hn₀ _ t ht Y _ W δ hδ ψ χ hW hψ hχ
  intro V
  obtain ⟨sm,hr,hsT,hn₃⟩ := hn₃ t ht
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hu (a i : L) := (hw a i).2
  let s := oldDensity n t
  obtain ⟨hl₁,hl₂⟩ := hL ψ χ hψ hχ
  let D := V.meanDependence M t (n+1)
  let A := V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P))
  let A₂ := V.fullEval M (n := n+1) t (fun P => inner₂ M π (emp P)^2)
  let S := grown V M (n := n) s gapSize
  let a := fun μ : Law L => ∫ u, lin M π χ u ∂μ.toMeasure
  have hS₀ : S ≤ B₃*(1/n+D) := (hn₃ V).2
  have hA : 0 ≤ A := by
    have h := V.full_mono M t (n := n+1) (F := fun _ => 0) fun P => inner₂_nonneg M π (emp P)
    rwa [V.full_const] at h
  have hA₂ : 0 ≤ A₂ := by
    have h := V.full_mono M t (n := n+1) (F := fun _ => 0) fun P =>
      sq_nonneg (inner₂ M π (emp P))
    rwa [V.full_const] at h
  have hD : 0 ≤ D := dependence_nonneg V t
  have ha (μ : Law L) : |a μ| ≤ K*inner M π μ := by
    have h := rough_integral (M := M) (π := π) μ (lin M π χ).continuous (r := K) (s := 0)
      (fun v => by simpa using lin_abs hK hχ v)
    rwa [zero_mul,add_zero] at h
  let X₁ := V.fullEval M (n := n+1) t (fun P => a (emp P)*∫ u, lin M π ψ u ∂(emp P).toMeasure)
  let X₂ := V.fullEval M (n := n+1) t
    (fun P => a (emp P)*∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure)
  let Y₁ := V.fullEval M (n := n) s
    (fun Q => a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (lin M π ψ)))
  let Y₂ := V.fullEval M (n := n) s
    (fun Q => a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (linMean M π ψ (emp Q))))
  have t₁ : |X₁-Y₁| ≤ e₁*A+B₁*(1/n+D+δ) := by
    have h := hn₁ t ht W δ hδ _ hW hl₁
    simp only [scaled_mean,kernel_scale,value_scale M hr.le] at h
    exact h
  have t₂ : |X₂-Y₂| ≤ e₁*A+B₁*(1/n+D+δ) := by
    have h := hn₁ t ht W δ hδ _ hW hl₂
    simp only [scaled_mean,kernel_scale,value_scale M hr.le] at h
    exact h
  have t₃ : |Y₁-s*Y₂| ≤ J₂*K^2*(e₂*(4*A+8*S)+(32*A₂+512*S)/(4*e₂)) := by
    have hs : s*Y₂ = V.fullEval M (n := n) s (fun Q =>
        s*(a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (linMean M π ψ (emp Q))))) :=
      (V.full_mul M s s _).symm
    rw [hs]
    have h := full_close (M := M) (n := n) V s
      (F := fun Q => a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (lin M π ψ)))
      (G := fun Q => s*(a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (linMean M π ψ (emp Q)))))
      (H := fun Q => J₂*K^2*(e₂*inner₂ M π (emp Q)+(4*e₂)⁻¹*inner₂ M π (emp Q)^2)) fun Q => by
        have h₄ := hS K s ψ (emp Q) W hK hψ hr.le hsT hW
        have hm := inner_nonneg M π (emp Q)
        have hm₂ := inner₂_nonneg M π (emp Q)
        have h₅ := cubic_split (x := inner M π (emp Q)) he₂ (inner_sq M π (emp Q))
        have h₆ : inner M π (emp Q)*inner M π (emp Q)^2 ≤
            inner M π (emp Q)*inner₂ M π (emp Q) :=
          mul_le_mul_of_nonneg_left (inner_sq M π (emp Q)) hm
        rw [show a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (lin M π ψ))-
          s*(a (emp Q)*M.bpValue s (emp Q) (W.kernelTest (linMean M π ψ (emp Q)))) =
          a (emp Q)*(M.bpValue s (emp Q) (W.kernelTest (lin M π ψ))-
            s*M.bpValue s (emp Q) (W.kernelTest (linMean M π ψ (emp Q)))) by ring,abs_mul]
        apply (mul_le_mul (ha (emp Q)) h₄ (abs_nonneg _) (by positivity)).trans
        have h₇ : inner₂ M π (emp Q)^2/(4*e₂) = (4*e₂)⁻¹*inner₂ M π (emp Q)^2 := by
          rw [div_eq_inv_mul]
        rw [h₇] at h₅
        have h₈ := mul_le_mul_of_nonneg_left (h₆.trans h₅) (by positivity : 0 ≤ J₂*K^2)
        linarith
    apply h.trans
    rw [V.full_mul,V.full_add,V.full_mul,V.full_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_eq_inv_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (old_bound V sm hu old_first) he₂.le)
      (mul_le_mul_of_nonneg_left (old_bound V sm hu old_second) (by positivity))
  have t₄ : |X₂| ≤ C₃ := by
    have h := full_close (M := M) (n := n+1) V t
      (F := fun P => a (emp P)*∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure)
      (G := fun _ => 0) (H := fun _ => C₃) fun P => by
        rw [sub_zero,abs_mul]
        have h₄ : |a (emp P)| ≤ K*2 :=
          (ha _).trans (mul_le_mul_of_nonneg_left (inner_le M π _) hK)
        have h₅ : |∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure| ≤
            (2*b+4*b^2/d)*K*2 := by
          have h₆ := norm_integral_le_of_norm_le_const (μ := (emp P).toMeasure)
            (f := fun u => linMean M π ψ (emp P) u) (C := (2*b+4*b^2/d)*K*2)
            (Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs]
              exact ((linMean_soft (π := π) hd hw hK hψ (emp P)).1 u).trans
                (mul_le_mul_of_nonneg_left (inner_le M π _) (by positivity)))
          simpa using h₆
        exact mul_le_mul h₄ h₅ (abs_nonneg _) (by positivity)
    rwa [V.full_const,V.full_const,sub_zero] at h
  have t₅ : |s-t| ≤ T*(1/n) := by
    rw [abs_sub_comm,old_gap,abs_of_nonneg (by have := ht.1;positivity)]
    calc
      t/((n:ℝ)+1) ≤ T/n := div_le_div₀ hT.le ht.2 hn (by linarith)
      _ = _ := by ring
  have t₆ : |s*Y₂-t*X₂| ≤ T*(e₁*A+B₁*(1/n+D+δ))+T*(1/n)*C₃ := by
    rw [show s*Y₂-t*X₂ = s*(Y₂-X₂)+(s-t)*X₂ by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_sub_comm Y₂]
    exact add_le_add (mul_le_mul hsT t₂ (abs_nonneg _) hT.le)
      (mul_le_mul t₅ t₄ (abs_nonneg _) (by positivity))
  have hfin : |X₁-t*X₂| ≤ e₁*A+B₁*(1/n+D+δ)+J₂*K^2*(e₂*(4*A+8*S)+(32*A₂+512*S)/(4*e₂))+
      (T*(e₁*A+B₁*(1/n+D+δ))+T*(1/n)*C₃) := by
    rw [show X₁-t*X₂ = X₁-Y₁+(Y₁-s*Y₂)+(s*Y₂-t*X₂) by ring]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add t₁ t₃) t₆)
  change |X₁-t*X₂| ≤ ε*A+_*(1/n+D+δ+A₂)
  apply hfin.trans
  have g₁ : (1+T)*(e₁*A) = ε/2*A := by
    unfold e₁
    field_simp
  have g₂ : J₂*K^2*(e₂*(4*A)) ≤ ε/2*A := by
    have h : J₂*K^2*e₂ ≤ ε/8 := by
      unfold e₂
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [(by positivity : 0 ≤ ε*8)]
    calc
      _ = J₂*K^2*e₂*(4*A) := by ring
      _ ≤ ε/8*(4*A) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have g₃ : J₂*K^2*((8*e₂+128/e₂)*S) ≤ J₂*K^2*((8*e₂+128/e₂)*(B₃*(1/n+D))) := by gcongr
  have g₄ : J₂*K^2*(e₂*(4*A+8*S)+(32*A₂+512*S)/(4*e₂)) =
      J₂*K^2*(e₂*(4*A))+J₂*K^2*((8*e₂+128/e₂)*S)+J₂*K^2*(8/e₂*A₂) := by
    field_simp
    ring
  have hδ₀ := hδ.1.le
  have hx : 0 ≤ 1/(n:ℝ) := by positivity
  have g₅ : 0 ≤ (1+T)*B₁*A₂ := by positivity
  have g₆ : 0 ≤ J₂*K^2*((8*e₂+128/e₂)*B₃)*(δ+A₂) := by positivity
  have g₇ : 0 ≤ J₂*K^2*(8/e₂)*(1/n+D+δ) := by positivity
  have g₈ : 0 ≤ T*C₃*(D+δ+A₂) := by positivity
  rw [g₄]
  linarith

end Inside
end Visibility

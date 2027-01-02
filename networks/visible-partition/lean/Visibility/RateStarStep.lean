module
public import Visibility.RateOneChild

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! One step of the recursion for linear and quadratic functions of the hidden part. -/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b K : ℝ}

/-- The three insertions compared in one step. -/
theorem step_integral (f N : C(Msg L,ℝ)) (μ : Law L) (x : Msg L)
    (hN : N x = ∫ v, M.link (blur M π x) v*f (attach M (blur M π x) v) ∂μ.toMeasure) :
    (grow M μ f-grow M (blurLaw M π μ) f-N) x =
      ∫ v, (M.link x v*f (attach M x v)-M.link x (blur M π v)*f (attach M x (blur M π v))-
        M.link (blur M π x) v*f (attach M (blur M π x) v)) ∂μ.toMeasure := by
  have h₁ := compact_int (μ := μ.toMeasure) (action_cont M f x)
  have hc : Continuous fun v => M.link x (blur M π v)*f (attach M x (blur M π v)) :=
    (action_cont M f x).comp (blur_cont M π)
  have h₂ := compact_int (μ := μ.toMeasure) hc
  have h₃ := compact_int (μ := μ.toMeasure) (action_cont M f (blur M π x))
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,grow_blur,grow_apply,hN,
    ← integral_sub h₁ h₂]
  exact (integral_sub (h₁.sub h₂) h₃).symm

theorem step_cont (f : C(Msg L,ℝ)) (x : Msg L) :
    Continuous fun v => M.link x v*f (attach M x v)-
      M.link x (blur M π v)*f (attach M x (blur M π v))-
      M.link (blur M π x) v*f (attach M (blur M π x) v) :=
  ((action_cont M f x).sub ((action_cont M f x).comp (blur_cont M π))).sub
    (action_cont M f (blur M π x))

theorem lin_tame (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (μ : Law L) :
    Tame M π (grow M μ (lin M π ψ)-grow M (blurLaw M π μ) (lin M π ψ)-linMean M π ψ μ) 0
      ((2*b+8*b^2/d)*K*inner M π μ) 0 := by
  intro x
  rw [step_integral _ _ μ x (by simp only [lin_child he];rfl)]
  have hh := rough_integral (M := M) (π := π) μ (step_cont (lin M π ψ) x)
    (r := (2*b+8*b^2/d)*K*rough M π x) (s := 0) (fun v =>
      (lin_mixed he hd hw hK h x v).trans_eq (by ring))
  exact hh.trans_eq (by ring)

theorem quad_tame (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) {μ : Law L} {R : ℝ}
    (hR : ∀ ψ : L → C(Msg L,ℝ), (∀ c, Soft 1 (ψ c)) →
      |∫ u, lin M π ψ u ∂μ.toMeasure| ≤ R) :
    Tame M π (grow M μ (quad M π φ)-grow M (blurLaw M π μ) (quad M π φ)-quadMean M π φ μ) 0
      (8*b^2*(3*b*K/d^2+K/d)*R+12*b^2*(3*b*K/d^2+K/d)*inner₂ M π μ)
      (12*b^2*(3*b*K/d^2+K/d)*inner M π μ) := by
  intro x
  obtain ⟨c,-⟩ := SBM.some_pos x
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  rw [step_integral _ _ μ x (by simp only [quad_child he];rfl)]
  have hc : Continuous fun v => cross M π φ x v := by
    simp only [cross_lin he]
    exact (lin M π (mixed M π φ x)).continuous
  let F := fun v => M.link x v*quad M π φ (attach M x v)-
    M.link x (blur M π v)*quad M π φ (attach M x (blur M π v))-
    M.link (blur M π x) v*quad M π φ (attach M (blur M π x) v)
  have hF : Continuous F := step_cont (M := M) (π := π) (quad M π φ) x
  have h₁ : Integrable (fun v => F v-cross M π φ x v) μ.toMeasure := compact_int (hF.sub hc)
  have h₂ : Integrable (fun v => cross M π φ x v) μ.toMeasure := compact_int hc
  have hs : ∫ v, F v ∂μ.toMeasure = (∫ v, (F v-cross M π φ x v) ∂μ.toMeasure)+
      ∫ v, cross M π φ x v ∂μ.toMeasure := by
    rw [← integral_add h₁ h₂]
    exact integral_congr_ae (Eventually.of_forall fun v => (sub_add_cancel _ _).symm)
  change |∫ v, F v ∂μ.toMeasure| ≤ _
  rw [hs]
  have t₁ := rough_integral (M := M) (π := π) μ (f := fun v => F v-cross M π φ x v) (hF.sub hc)
    (r := 12*b^2*(3*b*K/d^2+K/d)*rough M π x^2) (s := 12*b^2*(3*b*K/d^2+K/d)*rough M π x)
    (fun v => (quad_mixed he hd hw hK h x v).trans_eq (by ring))
  have t₂ := lin_scale hR (mul_nonneg (by positivity) (rough_nonneg M π x))
    (mixed_soft he hd hw hK h x)
  simp only [← cross_lin he] at t₂
  refine ((abs_add_le _ _).trans (add_le_add t₁ t₂)).trans_eq ?_
  ring

/-- A linear function of the hidden part at a new vertex: one child is hidden. -/
theorem lin_star (he : M.Equitable π) (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K t : ℝ) (ψ : L → C(Msg L,ℝ)) (μ : Law L) {Y : Type v} [Fintype Y]
      (W : Side L Y), 0 ≤ K → (∀ a, Soft K (ψ a)) → 0 ≤ t → t ≤ T → W.Coarse π →
      |M.bpValue t μ (W.kernelTest (lin M π ψ))-
        t*M.bpValue t μ (W.kernelTest (linMean M π ψ μ))| ≤ J*K*inner M π μ^2 := by
  have hb₀ : 0 < b := hd.trans_le hb
  let J₀ := 3*b*(2*b+4*b^2/d)+(2*b+8*b^2/d)
  have hJ₀ : 0 ≤ J₀ := by unfold J₀;positivity
  refine ⟨Real.exp (T*(4*spread d b))*J₀,by positivity,?_⟩
  intro K t ψ μ Y _ W hK h ht hT hW
  have hm := inner_nonneg M π μ
  have hN := soft_tame (π := π) hw (by positivity) (linMean_soft (π := π) hd hw hK h μ) μ
  have hh := one_child he hd hb hb' hw ht hW μ (by positivity) (by positivity) le_rfl
    (fun x hx => lin_class ψ hx) (lin_tame he hd hw hK h μ) hN
  apply hh.trans
  have hs : 0 ≤ spread d b := zero_le_one.trans (spread_one hd hb hb')
  have h₁ : Real.exp (t*(4*spread d b)) ≤ Real.exp (T*(4*spread d b)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (by positivity))
  calc
    _ = Real.exp (t*(4*spread d b))*(J₀*K*inner M π μ^2) := by unfold J₀;ring
    _ ≤ Real.exp (T*(4*spread d b))*(J₀*K*inner M π μ^2) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

/-- A quadratic function of the hidden part at a new vertex. Two hidden children
enter only through linear functions averaged over the law. -/
theorem quad_star (he : M.Equitable π) (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K t R : ℝ) (φ : L → L → C(Msg L,ℝ)) (μ : Law L) {Y : Type v} [Fintype Y]
      (W : Side L Y), 0 ≤ K → (∀ a e, Soft K (φ a e)) → 0 ≤ t → t ≤ T → W.Coarse π →
      (∀ ψ : L → C(Msg L,ℝ), (∀ c, Soft 1 (ψ c)) → |∫ u, lin M π ψ u ∂μ.toMeasure| ≤ R) →
      |M.bpValue t μ (W.kernelTest (quad M π φ))-
        t*M.bpValue t μ (W.kernelTest (quadMean M π φ μ))| ≤
        J*K*(inner M π μ*(R+inner₂ M π μ)) := by
  have hb₀ : 0 < b := hd.trans_le hb
  let Θ := 3*b/d^2+1/d
  have hΘ : 0 < Θ := by unfold Θ;positivity
  let J₀ := 3*b*(12*b^2*Θ)+24*b^2*Θ
  have hJ₀ : 0 ≤ J₀ := by unfold J₀;positivity
  refine ⟨Real.exp (T*(4*spread d b))*J₀,by positivity,?_⟩
  intro K t R φ μ Y _ W hK h ht hT hW hR
  have hm := inner_nonneg M π μ
  have hm₂ := inner₂_nonneg M π μ
  have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR (fun _ => 0) fun c => by
    constructor
    · intro u
      simp
    · intro u v
      simpa using dist_nonneg' u v)
  have hN := soft_tame (π := π) hw (by positivity) (quadMean_soft (π := π) hd hw hK h μ) μ
  have hh := one_child he hd hb hb' hw ht hW μ (by positivity) (by positivity) (by positivity)
    (fun x hx => quad_class φ hx) (quad_tame he hd hw hK h hR) hN
  apply hh.trans
  have hs : 0 ≤ spread d b := zero_le_one.trans (spread_one hd hb hb')
  have h₁ : Real.exp (t*(4*spread d b)) ≤ Real.exp (T*(4*spread d b)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (by positivity))
  have hk : 3*b*K/d^2+K/d = K*Θ := by unfold Θ;ring
  have hk₂ : 8*b^2*(K/d)+4*b^2*(3*b*K/d^2) ≤ 12*b^2*(K*Θ) := by
    rw [← hk]
    have : 0 ≤ 4*b^2*(K/d)+8*b^2*(3*b*K/d^2) := by positivity
    linarith
  rw [hk]
  have h₂ : 3*b*((8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*inner₂ M π μ)*inner M π μ ≤
      3*b*(12*b^2*(K*Θ)*inner₂ M π μ)*inner M π μ := by gcongr
  have h₃ : 3*b*((8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*inner₂ M π μ)*inner M π μ+
      ((8*b^2*(K*Θ)*R+12*b^2*(K*Θ)*inner₂ M π μ)*inner M π μ+
        12*b^2*(K*Θ)*inner M π μ*inner₂ M π μ) ≤
      J₀*K*(inner M π μ*(R+inner₂ M π μ)) := by
    have h₄ : 0 ≤ (3*b*(12*b^2*Θ)+16*b^2*Θ)*K*(inner M π μ*R) := by positivity
    unfold J₀
    linarith
  calc
    _ ≤ Real.exp (t*(4*spread d b))*(J₀*K*(inner M π μ*(R+inner₂ M π μ))) :=
      mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ ≤ Real.exp (T*(4*spread d b))*(J₀*K*(inner M π μ*(R+inner₂ M π μ))) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

end Inside
end Visibility

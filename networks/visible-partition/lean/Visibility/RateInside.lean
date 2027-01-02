module
public import Visibility.RateStage
public import Visibility.TailsNear
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The hidden part of the predicted edges has a bounded total mean square whenever
convex tests keep the empirical law below the limit law.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {a : Law L} {d b ρ s T : ℝ}

omit [DecidableEq L] [Nonempty L] in
theorem integral_dist (μ : Law L) (f h : C(Msg L,ℝ)) {φ : Msg L → Msg L} (hφ : Continuous φ) :
    |∫ u, f (φ u) ∂μ.toMeasure-∫ u, h (φ u) ∂μ.toMeasure| ≤ ‖f-h‖ := by
  have h₀ := integral_sub (μ := μ.toMeasure) (f := fun u => f (φ u)) (g := fun u => h (φ u))
    (compact_int (f.continuous.comp hφ)) (compact_int (h.continuous.comp hφ))
  rw [← h₀]
  have h₁ := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun u => f (φ u)-h (φ u)) (C := ‖f-h‖)
    (Eventually.of_forall fun u => (f-h).norm_coe_le_norm (φ u))
  simpa using h₁

omit [DecidableEq L] [Nonempty L] in
theorem integral_norm (μ : Law L) (f : C(Msg L,ℝ)) {φ : Msg L → Msg L} (hφ : Continuous φ) :
    |∫ u, f (φ u) ∂μ.toMeasure| ≤ ‖f‖ := by
  simpa using integral_dist μ f 0 hφ

section sequence
variable {g : ℕ → C(Msg L,ℝ)} (S : ∀ i, Stage.{u,v} M π a s g i)

theorem Stage.second (i : ℕ) :
    (Stage.chain S).mean M i (fun P => inner₂ M π (emp P)^2) ≤
      17/((i:ℝ)+1)*(Stage.chain S).A M i := by
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  have h := Stage.near_mean S i (F := fun P => inner₂ M π (emp P)^2) (x := 1/((i:ℝ)+1))
    (y := 16) (by norm_num) (fun P hP => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hP.2 (inner₂_nonneg M π _)) fun P => by
      have h₁ := inner₂_nonneg M π (emp P)
      have h₂ := inner₂_le (M := M) (π := π) (emp P)
      have h₃ : 0 ≤ 1/((i:ℝ)+1)*inner₂ M π (emp P) := by positivity
      nlinarith
  apply h.trans_eq
  ring

/-- The gap of one test at one posterior. -/
def testGap (M : SBM L) (π : Grouping L C) (a : Law L) (f : C(Msg L,ℝ)) (μ : Law L) : ℝ :=
  |∫ u, f (blur M π u) ∂μ.toMeasure-∫ u, f u ∂a.toMeasure|

omit [Nonempty L] in
omit [DecidableEq L] in
theorem testGap_le (f : C(Msg L,ℝ)) (μ : Law L) : testGap M π a f μ ≤ 2*‖f‖ := by
  have h₁ := integral_norm μ f (blur_cont M π)
  have h₂ := integral_norm a f continuous_id
  have h₃ := abs_sub (∫ u, f (blur M π u) ∂μ.toMeasure) (∫ u, f u ∂a.toMeasure)
  change |_| ≤ _
  simp only [id] at h₂
  linarith

omit [Nonempty L] in
omit [DecidableEq L] in
theorem testGap_close (f h : C(Msg L,ℝ)) (μ : Law L) :
    testGap M π a f μ ≤ 2*‖f-h‖+testGap M π a h μ := by
  have h₁ := integral_dist μ f h (blur_cont M π)
  have h₂ := integral_dist a f h continuous_id
  simp only [id] at h₂
  unfold testGap
  rw [abs_le] at h₁ h₂
  have h₃ := abs_le.mp (le_refl |∫ u, h (blur M π u) ∂μ.toMeasure-∫ u, h u ∂a.toMeasure|)
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem Stage.law (hg : DenseRange g) (f : C(Msg L,ℝ)) : Negl ((Stage.chain S).A M) fun i =>
    (Stage.chain S).mean M i fun P => inner₂ M π (emp P)*testGap M π a f (emp P) := by
  intro ε hε
  obtain ⟨j,hj⟩ := hg.exists_dist_lt f (show 0 < ε/8 by positivity)
  rw [dist_eq_norm] at hj
  have h₁ : Tendsto (fun i : ℕ => (1+8*‖f‖)/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h₁.eventually_lt_const (half_pos hε),eventually_ge_atTop j] with i hi hij
  have hf := norm_nonneg f
  have h₂ : 0 ≤ (Stage.chain S).mean M i fun P => inner₂ M π (emp P)*testGap M π a f (emp P) := by
    have h := (Stage.chain S).mean_mono M i (F := fun _ => 0)
      (G := fun P => inner₂ M π (emp P)*testGap M π a f (emp P))
      fun P => mul_nonneg (inner₂_nonneg M π _) (abs_nonneg _)
    rwa [(Stage.chain S).mean_const] at h
  rw [abs_of_nonneg h₂]
  have h₃ := Stage.near_mean S i
    (F := fun P => inner₂ M π (emp P)*testGap M π a f (emp P)) (x := ε/4+1/((i:ℝ)+1))
    (y := 8*‖f‖) (by positivity) (fun P hP => by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inner₂_nonneg M π _)
      have h₄ := testGap_close (M := M) (π := π) (a := a) f (g j) (emp P)
      have h₅ : testGap M π a (g j) (emp P) ≤ 1/((i:ℝ)+1) := hP.1 (g j) (firstTests_mem g hij)
      linarith) fun P => by
      have h₄ := testGap_le (M := M) (π := π) (a := a) f (emp P)
      have h₅ := inner₂_nonneg M π (emp P)
      have h₆ := inner₂_le (M := M) (π := π) (emp P)
      have h₇ : 0 ≤ (ε/4+1/((i:ℝ)+1))*inner₂ M π (emp P) := by positivity
      have h₈ := mul_le_mul h₆ h₄ (abs_nonneg _) (by norm_num)
      linarith
  apply h₃.trans
  refine mul_le_mul_of_nonneg_right ?_ (Stage.size_pos S i).le
  have h₄ : ε/4+1/((i:ℝ)+1)+8*‖f‖/((i:ℝ)+1) = ε/4+(1+8*‖f‖)/((i:ℝ)+1) := by ring
  rw [h₄]
  linarith

/-- All errors of the sequence are negligible. -/
theorem Stage.tight (hg : DenseRange g) : (Stage.chain S).Tight M a where
  positive := Stage.size_pos S
  size := negl_rate (K := 2) (fun i => (Stage.size_pos S i).le) fun i => by
    have h := (Stage.costs S i).2.2.1
    have hN : 0 < (Stage.chain S).N i := (Stage.chain S).pos i
    have hN₁ : (1:ℝ) ≤ (Stage.chain S).N i := by exact_mod_cast hN
    have h₁ : 1/((Stage.chain S).N i:ℝ) ≤ 2*(1/(((Stage.chain S).N i+1:ℕ):ℝ)) := by
      push_cast
      rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    rw [abs_of_nonneg (by positivity)]
    apply h₁.trans
    have h₂ : 2/((i:ℝ)+1)*(Stage.chain S).A M i =
      2*((Stage.chain S).A M i*(1/((i:ℝ)+1))) := by ring
    rw [h₂]
    linarith
  dep := negl_rate (K := 1) (fun i => (Stage.size_pos S i).le) fun i => by
    have h := (Stage.costs S i).1
    have h₁ : 0 ≤ ((Stage.chain S).V i).meanDependence M ((Stage.chain S).t i)
      ((Stage.chain S).N i+1) := (full_meanfn _ M _).nonneg burden_nonneg
    rw [abs_of_nonneg h₁,mul_comm]
    exact h
  layer := negl_rate (K := 1) (fun i => (Stage.size_pos S i).le) fun i => by
    have h := (Stage.costs S i).2.1
    rw [abs_of_nonneg ((Stage.chain S).thin i).1.le,mul_comm]
    exact h
  second := negl_rate (K := 17) (fun i => (Stage.size_pos S i).le) fun i => by
    have h₂ : 0 ≤ (Stage.chain S).mean M i fun P => inner₂ M π (emp P)^2 := by
      have h := (Stage.chain S).mean_mono M i (F := fun _ => 0)
        (G := fun P => inner₂ M π (emp P)^2) fun P => sq_nonneg _
      rwa [(Stage.chain S).mean_const] at h
    rw [abs_of_nonneg h₂]
    exact Stage.second S i
  law f := Stage.law S hg f

end sequence

omit [Fintype C] [DecidableEq C] [DecidableEq L] [Nonempty L] in
omit [Fintype L] in
theorem coarse_append {Y Z : Type*} [Fintype Y] [Fintype Z] [Fintype C] {W : Side L Y}
    {H : Side L Z} (hW : W.Coarse π) (hH : H.Coarse π) : (W.append H).Coarse π := by
  intro x y h
  change (W.kernel x).bind (fun _ => H.kernel x) = (W.kernel y).bind (fun _ => H.kernel y)
  rw [hW x y h,hH x y h]

omit [DecidableEq L] [Nonempty L] in
omit [Fintype L] in
theorem coarse_gate [Nonempty C] {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (gate (Side.classNoise π) hp).Coarse π := by
  intro x y h
  apply weights_ext
  intro o
  have h₁ : (Side.classNoise π).kernel x = (Side.classNoise π).kernel y := by
    change (noisy : Side C C).kernel (π.val x) = (noisy : Side C C).kernel (π.val y)
    rw [h]
  cases o
  · change p*((Side.classNoise π).kernel x).weight _ = p*((Side.classNoise π).kernel y).weight _
    rw [h₁]
  · rfl

end Inside

namespace SBM
open Inside MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
  [Nonempty L] [Nonempty C]

/-- If the bound fails, then there are networks with arbitrarily small errors. -/
theorem stage_exists {M : SBM L} {π : Grouping L C} {a : M.Domain} {d b ρ s : ℝ}
    (hM : Margins M d b ρ) (he : M.Equitable π) (hn : NearLimit.{u,v} M π a.val s)
    (h : ¬HiddenBound.{u,v} M π a s) (g : ℕ → C(Msg L,ℝ)) (i : ℕ) :
    Nonempty (Stage.{u,max u v} M π a.val s g i) := by
  have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
  obtain ⟨R,f,ε,hf,hε,hr⟩ := hn (firstTests g i) (1/((i:ℝ)+1)) (by positivity)
  by_contra hno
  refine h ⟨R,f,ε,hf,hε,fun u w hu hw K D => ?_⟩
  obtain ⟨B₀,hB₀,h₁⟩ := hr u w hu hw K D
  obtain ⟨B,h₂⟩ := settle.{u,v} hM he (x := u/2) (y := u) (w := w)
    (θ := 1/(((i:ℝ)+1)*(1+B₀))) (half_pos hu.1) (half_lt_self hu.1) hu.2 hw.1 hw.2 (by positivity)
  refine ⟨B,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop (i+2)] with n h₃ h₄ h₅ _ t ht Y _ W hW hD hl hK
  by_contra hB
  obtain ⟨ζ,δ,hζ,hδ,h₆,h₇,h₈,h₉⟩ := h₄ t W (not_le.mp hB)
  have h₁₀ := h₃ t ht W hD hl hK ζ δ hζ hδ h₆ h₇ h₈
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact hno ⟨{
    N := m
    pos := by omega
    large := by omega
    Y := Y × (C ⊕ Unit)
    W := W.append (gate (Side.classNoise π) hζ)
    coarse := coarse_append hW (coarse_gate hζ)
    δ := δ
    thin := hδ
    t := t
    range := ht
    β := B₀
    nonneg := hB₀
    small := h₉
    near := h₁₀ }⟩

/-- The bound for the hidden part. -/
theorem hidden_goal (M : SBM L) (π : Grouping L C) : HiddenGoal.{u,v} M π := by
  intro T s a hT hs hf hc hB
  by_cases h₀ : 0 < s
  · by_contra h
    obtain ⟨d,b,ρ,hM⟩ := margins M
    have he := M.classes_equitable π hT hf hc
    have ha := classy_of_fixed hT hf hc
    obtain ⟨g,hg⟩ := TopologicalSpace.exists_dense_seq C(Msg L,ℝ)
    have S := fun i => Classical.choice (stage_exists hM he (near_limit a.property ha s) h g i)
    exact (Stage.tight S hg).false he hM ha h₀ hs hB
  · refine ⟨0,Fin.elim0,1,fun r => r.elim0,one_pos,fun u w hu hw K D => ⟨0,?_⟩⟩
    exact Eventually.of_forall fun n _ t ht => absurd (ht.1.trans_le ht.2) h₀

end SBM
end Visibility

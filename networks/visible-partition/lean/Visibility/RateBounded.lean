module
public import Visibility.RateStable

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The common limit of two nearby approximate fixed points is bounded along paths. -/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u v
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t T : ℝ}
variable [DecidableEq L] [Nonempty L] {ι : Type*} {U : Ultrafilter ι} {J : ι → Type}
  [∀ i, Fintype (J i)] {Z : Type v} [Fintype Z] {D : ℝ} {τ : ι → ℝ}

section mean
variable {J₀ : Type*} [Fintype J₀] (W : Side L J₀) (H : Side L Z)

omit [DecidableEq L] [Nonempty L] in
theorem mean_distance (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t) (hT : t ≤ T) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1) (x y : M.Domain) :
    radius (gap x.val (meanLaw M (clock_continuous M W H ht hs) x y)) hd b r ^ 2 ≤
      (Ordered.defect M W H ht hd b r x s+
        (2+exp (T*2*b))*radius (gap y.val x.val) hd b r)^2 := by
  let K := clock M W H ht s
  let R := radius (gap y.val x.val) hd b r
  have hR : 0 ≤ R := radius_nonneg _ hd hb.le hr.le
  let B := (Ordered.defect M W H ht hd b r x s+(2+exp (T*2*b))*R)^2
  have hp := trace_family M (clock_continuous M W H ht hs) x y
  have hh := hp.square hd hb hr x.val (integrable_const B) (fun v => by
    let z := onLine M x y v
    have h₁ : radius (gap z.val x.val) hd b r ≤ R := by
      change radius (gap (chord x.val y.val v) x.val) hd b r ≤ R
      rw [chord_gap]
      apply (radius_smul _ hd hb.le hr.le _).trans
      have h₂ : |clip v| ≤ 1 := by
        rw [abs_le]
        have h₃ : 0 ≤ clip v := le_max_left _ _
        have h₄ : clip v ≤ 1 := max_le zero_le_one (min_le_right _ _)
        constructor <;> linarith
      exact mul_le_of_le_one_left hR h₂
    have h₂ := defect_transport M W H (T := T) (U := 1) hd hb hr hw ht hT z x ⟨hs,hs'⟩ ⟨hs,hs'⟩
    rw [sub_self,abs_zero,mul_zero,add_zero] at h₂
    have h₃ := triangular hd hb hr x.val z.val (K z).val
    have h₄ : radius (gap z.val (K z).val) hd b r = Ordered.defect M W H ht hd b r z s := rfl
    have h₅ : radius (gap x.val z.val) hd b r = radius (gap z.val x.val) hd b r :=
      radius_symm hd hb.le hr.le _ _
    rw [h₄,h₅] at h₃
    rw [h₅] at h₂
    have h₆ : radius (gap x.val (K z).val) hd b r ≤
        Ordered.defect M W H ht hd b r x s+(2+exp (T*2*b))*R := by
      have h₇ : (1+exp (T*2*b))*radius (gap z.val x.val) hd b r ≤ (1+exp (T*2*b))*R := by gcongr
      linarith
    exact pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le) h₆ 2)
  rw [integral_const,probReal_univ,one_smul] at hh
  exact hh

end mean

variable (W : ∀ i, Side L (J i)) (H : Side L Z)

theorem stable_limit (hH : reveals H) (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hD : 0 < D)
    (hW : ∀ i, MarkFlow.MomentBound (W i) D) (hτ : ∀ i, 0 < τ i) (hT : ∀ i, τ i ≤ T)
    (ht : Tendsto τ U (𝓝 t)) (ht₀ : 0 < t) {x y : ι → M.Domain} {s z : ι → ℝ}
    (ho : ∀ i, Astra.Refines (x i).val (y i).val) (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, s i < z i)
    (hz' : ∀ i, z i ≤ 1) (hα : Tendsto (fun i => z i-s i) U (𝓝 0))
    (hδ : ∀ m : ℕ, ∀ᶠ i in (U : Filter ι),
      Ordered.defect M (W i) H (hτ i).le hd b r (x i) (s i)+
        Ordered.defect M (W i) H (hτ i).le hd b r (y i) (z i) ≤ (z i-s i)^m)
    {ξ : M.Domain} (hx : Tendsto x U (𝓝 ξ)) (hy : Tendsto y U (𝓝 ξ)) {u : Msg L}
    (hu : u ∈ ξ.val.toMeasure.support) (hu' : Interior u) : Bounded M t ξ.val := by
  have hb₀ : 0 < b := hd.trans hb
  obtain ⟨ρ,κ,hρ,hκ,hn⟩ := uniform_noise.{0,v} M T 1 hD
  let δ := fun i => Ordered.defect M (W i) H (hτ i).le hd b r (x i) (s i)+
    Ordered.defect M (W i) H (hτ i).le hd b r (y i) (z i)
  have hdn (i) (p : M.Domain) (v : ℝ) : 0 ≤ Ordered.defect M (W i) H (hτ i).le hd b r p v :=
    radius_nonneg _ hd hb.le hr.le
  have hδ₀ (i) : 0 ≤ δ i := add_nonneg (hdn _ _ _) (hdn _ _ _)
  let χ := fun i => meanLaw M (clock_continuous M (W i) H (hτ i).le (hs i)) (x i) (y i)
  have hδz : Tendsto δ U (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα
      (Eventually.of_forall hδ₀)
    filter_upwards [hδ 1] with i hi
    rwa [pow_one] at hi
  have hxv := law_tendsto hx
  have hyv := law_tendsto hy
  have hR : Tendsto (fun i => radius (gap (y i).val (x i).val) hd b r) U (𝓝 0) := by
    have h₁ := (radius_weak hd hb.le hr hyv).add (radius_weak hd hb.le hr hxv)
    rw [add_zero] at h₁
    refine squeeze_zero (fun _ => radius_nonneg _ hd hb.le hr.le) (fun i => ?_) h₁
    have h₂ := triangular hd hb hr (y i).val ξ.val (x i).val
    rw [radius_symm hd hb.le hr.le ξ.val (x i).val] at h₂
    exact h₂
  have hχ : Tendsto χ U (𝓝 ξ.val) := by
    apply weak_pair hd hb.le hr _ hxv
    have h₁ := hδz.add (hR.const_mul (2+exp (T*2*b)))
    rw [mul_zero,add_zero] at h₁
    refine squeeze_zero (fun _ => radius_nonneg _ hd hb.le hr.le) (fun i => ?_) h₁
    have h₂ := mean_distance (W i) H hd hb hr hw (hτ i).le (hT i) (hs i)
      ((hz i).le.trans (hz' i)) (x i) (y i)
    have h₃ := radius_nonneg (gap (y i).val (x i).val) hd hb.le hr.le
    have h₄ := abs_le_of_sq_le_sq h₂ (by
      have := hdn i (x i) (s i)
      positivity)
    rw [radius_symm hd hb.le hr.le]
    have h₅ := (le_abs_self _).trans h₄
    exact h₅.trans (add_le_add (le_add_of_nonneg_right (hdn _ _ _)) le_rfl)
  obtain ⟨a₀,_,ha₀⟩ := Finset.exists_min_image Finset.univ (fun a : L × L => bridgeMoment ξ.val a)
    Finset.univ_nonempty
  let c₀ := bridgeMoment ξ.val a₀
  have hc₀ : 0 < c₀ := bridgeMoment_pos hu hu' a₀
  let c₁ := t/2*(c₀/2)
  have hc₁ : 0 < c₁ := by unfold c₁;positivity
  have hbr : ∀ᶠ i in (U : Filter ι), ∀ a : L × L, c₁ ≤ τ i*bridgeMoment (χ i) a := by
    have h₁ : ∀ᶠ i in (U : Filter ι), ∀ a : L × L, c₀/2 < bridgeMoment (χ i) a := by
      rw [eventually_all]
      intro a
      have h₂ := ((bridgeMoment_cont a).tendsto ξ.val).comp hχ
      apply h₂.eventually_const_lt
      have := ha₀ a (Finset.mem_univ _)
      change c₀/2 < bridgeMoment ξ.val a
      change c₀ ≤ _ at this
      linarith
    filter_upwards [h₁,ht.eventually_const_lt (half_lt_self ht₀)] with i hi hi' a
    exact mul_le_mul hi'.le (hi a).le (by positivity) (hτ i).le
  let Q₀ := (b/d*r)^2
  let κ' := κ*(MarkFlow.scale L*ρ)^2/4
  have hκ' : 0 < κ' := by have := MarkFlow.scale_pos L;unfold κ';positivity
  have hQ₀ : 0 < Q₀ := by unfold Q₀;positivity
  let E := max 2 (T*b)
  have hE : 2 ≤ E := le_max_left _ _
  let Q := Q₀*(2*b+1)/κ'
  have hQ : 0 ≤ Q := by unfold Q;positivity
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt E (one_lt_two (α := ℝ))
  have hscore (i) (k : ℕ) (a l : L × L) :
      (z i-s i)*Walk.score M (τ i) (χ i) k a l ≤ Q*(1+δ i*E^(k+1)) := by
    have hα₀ := sub_pos.mpr (hz i)
    have h₁ := source_score (M := M) (χ := χ i) (μ := (x i).val) (ν := (y i).val)
      (α := (z i-s i)*κ') (δ := δ i) (Q := Q₀) (E := E) (ho i) (hτ i).le hb₀.le (by positivity)
      (hδ₀ i) hQ₀.le hE ((mul_le_mul_of_nonneg_right (hT i) hb₀.le).trans (le_max_right _ _))
      (fun p i' a' => source_step (W i) H hd hb.le hr.le hw (hτ i).le (hs i) (hz i).le hρ hκ
        (hn (W i) (hW i) H hH (τ i) (hτ i).le (hT i) (y i).property (y i).property
          (Astra.Refines.refl _) (s i) (z i) (hs i) (hz i).le (hz' i)) p i' a') k a l
    have h₂ : benefit M (x i).val (y i).val l (Fin.elim0 : Children L 0) ≤ Q₀*(2*b) := by
      have h₃ := (le_abs_self _).trans (test_bound hd hb.le hr.le hw (Fin.elim0 : Children L 0) l
        (gap (y i).val (x i).val))
      rw [pow_zero,one_mul] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (gap_cap hd hb.le hr.le _ _) hQ₀.le)
    have h₃ : 0 ≤ δ i*E^(k+1) := mul_nonneg (hδ₀ i) (by positivity)
    have h₄ : Q*(1+δ i*E^(k+1)) = Q₀*(2*b+1)*(1+δ i*E^(k+1))/κ' := by unfold Q;ring
    rw [h₄,le_div_iff₀ hκ']
    have h₅ : 0 ≤ Q₀*(2*b*(δ i*E^(k+1))) := by positivity
    linarith only [h₁,h₂,h₅,hQ₀,mul_add Q₀ (2*b) 1]
  refine ⟨8/c₁,?_⟩
  intro k a l
  let G := Q*2*c₁/4+1
  let m := 2*(e*(k+1))
  have hlim : Tendsto (fun i => Walk.score M (τ i) (χ i) k a l) U (𝓝 (Walk.score M t ξ.val k a l)) :=
    (ht.pow k).mul (((moment_cont M k a l).tendsto ξ.val).comp hχ)
  apply le_of_tendsto hlim
  have hG : ∀ᶠ i in (U : Filter ι), (z i-s i)*G^m < 1 := by
    have h₁ := hα.mul_const (G^m)
    rw [zero_mul] at h₁
    exact h₁.eventually_lt_const one_pos
  filter_upwards [hbr,hδ (m+1),hG,hα.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with i h₁ h₂ h₃ h₄
  refine (doubling_bound (S := Walk.score M (τ i) (χ i)) hc₁
    (fun k a l => Walk.score_nonneg M (hτ i).le _ _ _ _) ?_ (sub_pos.mpr (hz i)) h₄ hQ
    (by linarith) he.le (hδ₀ i) (hscore i) rfl rfl h₂ h₃.le a l).le
  intro k' a' l'
  have h₅ := score_doubling M (hτ i).le (χ i) k' a' l'
  exact (mul_le_mul_of_nonneg_right (h₁ l') (sq_nonneg _)).trans h₅

end Rate
end Visibility

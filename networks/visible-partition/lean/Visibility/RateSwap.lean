module
public import Visibility.RateNegl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Replace the law of the visible vertex by the limit law. Finitely many test
functions of the class control the error, relative to the hidden mean square.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b ρ K : ℝ}

omit [Fintype C] [DecidableEq C] in
theorem point_net {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (Msg L), ∀ v : Msg L, ∃ w ∈ V, distance₁ v w ≤ η := by
  have hc (w : Msg L) : Continuous fun v : Msg L => distance₁ v w :=
    dist_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨V,hV⟩ := isCompact_univ.elim_finite_subcover (fun w : Msg L => {v | distance₁ v w < η})
    (fun w => isOpen_lt (hc w) continuous_const) (fun v _ => Set.mem_iUnion.mpr ⟨v,by
      change distance₁ v v < η
      rwa [dist_self']⟩)
  refine ⟨V,fun v => ?_⟩
  obtain ⟨w,hw,h⟩ := Set.mem_iUnion₂.mp (hV (Set.mem_univ v))
  exact ⟨w,hw,le_of_lt h⟩

/-- The distance of the class part of a law from the limit law, on finitely many tests. -/
def lawGap (M : SBM L) (π : Grouping L C) (a : Law L) (G : Finset C(Msg L,ℝ)) (μ : Law L) : ℝ :=
  ∑ g ∈ G, |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure|

theorem lawGap_nonneg (a : Law L) (G : Finset C(Msg L,ℝ)) (μ : Law L) : 0 ≤ lawGap M π a G μ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A family of averages that is uniformly Lipschitz in a parameter. -/
theorem average_net (a : Law L) {I : Type*} [Fintype I] (F : I → PairTest L) {k : ℝ} (hk : 0 ≤ k)
    (hF : ∀ i x, Soft k fun v => F i (v,x)) (hb : ∀ i x v, F i (v,blur M π x) = F i (v,x))
    {η : ℝ} (hη : 0 < η) : ∃ G : Finset C(Msg L,ℝ), ∀ (μ : Law L) (i : I) (v : Msg L),
      |partialMap (action μ) (F i) v-partialMap (action a) (F i) v| ≤ η+lawGap M π a G μ := by
  classical
  obtain ⟨V,hV⟩ := point_net (L := L) (η := η/(2*(k+1))) (by positivity)
  let g : I × Msg L → C(Msg L,ℝ) := fun z => (F z.1).curry z.2
  refine ⟨(Finset.univ ×ˢ V).image g,fun μ i v => ?_⟩
  obtain ⟨w,hw,hvw⟩ := hV v
  have hs (ν : Law L) : |partialMap (action ν) (F i) v-partialMap (action ν) (F i) w| ≤
      k*(η/(2*(k+1))) :=
    ((mean_soft (a := ν) (hF i)).2 v w).trans (mul_le_mul_of_nonneg_left hvw hk)
  have h₁ : k*(η/(2*(k+1))) ≤ η/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) two_pos]
    nlinarith only [hη,mul_nonneg hk hη.le]
  have h₂ : |partialMap (action μ) (F i) w-partialMap (action a) (F i) w| ≤
      lawGap M π a ((Finset.univ ×ˢ V).image g) μ := by
    have hm : g (i,w) ∈ (Finset.univ ×ˢ V).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,hw⟩)
    have h := Finset.single_le_sum (f := fun g : C(Msg L,ℝ) =>
      |∫ u, g (blur M π u) ∂μ.toMeasure-∫ u, g u ∂a.toMeasure|) (fun _ _ => abs_nonneg _) hm
    have he : ∫ u, g (i,w) (blur M π u) ∂μ.toMeasure = partialMap (action μ) (F i) w :=
      integral_congr_ae (Eventually.of_forall fun u => hb i u w)
    change |(∫ u, g (i,w) (blur M π u) ∂μ.toMeasure)-∫ u, g (i,w) u ∂a.toMeasure| ≤ _ at h
    rw [he] at h
    exact h
  have h₃ := hs μ
  have h₄ := hs a
  rw [abs_sub_comm] at h₄
  have h₅ := abs_sub_le (partialMap (action μ) (F i) v) (partialMap (action μ) (F i) w)
    (partialMap (action a) (F i) v)
  have h₆ := abs_sub_le (partialMap (action μ) (F i) w) (partialMap (action a) (F i) w)
    (partialMap (action a) (F i) v)
  linarith

theorem next_net (hM : Margins M d b ρ) (hK : 0 ≤ K) (a : Law L) {ψ : L → C(Msg L,ℝ)}
    (h : ∀ c, Soft K (ψ c)) {η : ℝ} (hη : 0 < η) : ∃ G : Finset C(Msg L,ℝ),
      ∀ (μ : Law L) (c : L) (v : Msg L),
        |next M π μ ψ c v-next M π a ψ c v| ≤ η+lawGap M π a G μ := by
  have hd := hM.low
  have hb : 0 < b := hd.trans_le hM.order
  refine average_net a (fun c => coefPair M π ψ c) (k := (2*b+4*b^2/d)*K) (by positivity)
    (fun c x => ⟨fun v => ?_,fun v w => ?_⟩) (fun c x v => ?_) hη
  · apply (coef_abs (π := π) hM.kernel hK h c x v).trans
    apply mul_le_mul_of_nonneg_right _ hK
    exact le_add_of_nonneg_right (by positivity)
  · have h₁ := coef_near (π := π) hd hM.kernel hK h c x x v w
    rwa [dist_self',zero_add] at h₁
  · change coef M π ψ c (blur M π x) v = coef M π ψ c x v
    unfold coef
    rw [blur_blur]

theorem next₂_net (hM : Margins M d b ρ) (hK : 0 ≤ K) (a : Law L) {φ : L → L → C(Msg L,ℝ)}
    (h : ∀ c e, Soft K (φ c e)) {η : ℝ} (hη : 0 < η) : ∃ G : Finset C(Msg L,ℝ),
      ∀ (μ : Law L) (c e : L) (v : Msg L),
        |next₂ M π μ φ c e v-next₂ M π a φ c e v| ≤ η+lawGap M π a G μ := by
  have hd := hM.low
  have hb : 0 < b := hd.trans_le hM.order
  have hc : 0 ≤ stepCost d b := by unfold stepCost;positivity
  obtain ⟨G,hG⟩ := average_net (M := M) (π := π) a (fun z : L × L => coefPair₂ M π φ z.1 z.2)
    (k := stepCost d b*K) (by positivity)
    (fun z x => ⟨fun v => by
      apply (coef₂_abs (π := π) hd hM.kernel hK h x v z.1 z.2).trans
      rw [← stepCost_eq]
      have : 0 ≤ 4*b^2*(K/d)+4*b^2*(3*b*K/d^2) := by positivity
      linarith,fun v w => by
      have h₁ := coef₂_near (π := π) hd hM.kernel hK h x x v w z.1 z.2
      rwa [dist_self',zero_add,stepCost_eq] at h₁⟩) (fun z x v => by
      change coef₂ M π φ (blur M π x) v z.1 z.2 = coef₂ M π φ x v z.1 z.2
      unfold coef₂
      rw [blur_blur]) hη
  exact ⟨G,fun μ c e v => hG μ (c,e) v⟩

/-! ### Two vertices drawn from the same law -/

theorem linMean_swap (ψ : L → C(Msg L,ℝ)) (μ : Law L) :
    ∫ x, linMean M π ψ μ x ∂μ.toMeasure = ∫ v, lin M π (next M π μ ψ) v ∂μ.toMeasure := by
  have hc : Continuous (Function.uncurry fun x v : Msg L =>
      ∑ c, hide M π v.val c*coef M π ψ c x v) := (linPair M π ψ).continuous
  simp only [linMean_apply]
  rw [integral_integral_swap (compact_int hc)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hc₁ (c : L) : Continuous fun x : Msg L => hide M π v.val c*coef M π ψ c x v :=
    continuous_const.mul (coef_vertex ψ c v)
  change ∫ x, ∑ c, hide M π v.val c*coef M π ψ c x v ∂μ.toMeasure = lin M π (next M π μ ψ) v
  rw [integral_finsetSum _ fun c _ => compact_int (hc₁ c),lin_apply]
  exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _

theorem quadMean_swap (φ : L → L → C(Msg L,ℝ)) (μ : Law L) :
    ∫ x, quadMean M π φ μ x ∂μ.toMeasure = ∫ v, quad M π (next₂ M π μ φ) v ∂μ.toMeasure := by
  have hc : Continuous (Function.uncurry fun x v : Msg L =>
      form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v)) := (quadPair M π φ).continuous
  simp only [quadMean_apply]
  rw [integral_integral_swap (compact_int hc)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hc₁ (c e : L) : Continuous fun x : Msg L =>
      hide M π v.val c*hide M π v.val e*coef₂ M π φ x v c e :=
    continuous_const.mul (coef₂_vertex φ c e v)
  change ∫ x, form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v) ∂μ.toMeasure =
    quad M π (next₂ M π μ φ) v
  unfold form
  rw [integral_finsetSum _ fun c _ => compact_int (continuous_finsetSum _ fun e _ => hc₁ c e),
    quad_apply]
  unfold form
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun e _ => compact_int (hc₁ c e)]
  exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _

/-- The mean with both vertices from the law against the limit law at the visible one. -/
theorem lin_swap (hM : Margins M d b ρ) (hK : 0 ≤ K) (a : Law L) {ψ : L → C(Msg L,ℝ)}
    (h : ∀ c, Soft K (ψ c)) {η : ℝ} (hη : 0 < η) : ∃ G : Finset C(Msg L,ℝ), ∀ μ : Law L,
      |∫ x, linMean M π ψ μ x ∂μ.toMeasure-∫ v, lin M π (next M π a ψ) v ∂μ.toMeasure| ≤
        inner M π μ*(η+lawGap M π a G μ) := by
  obtain ⟨G,hG⟩ := next_net (π := π) hM hK a h hη
  refine ⟨G,fun μ => ?_⟩
  have hg := lawGap_nonneg (M := M) (π := π) a G μ
  rw [linMean_swap,← integral_sub (compact_int (lin M π _).continuous)
    (compact_int (lin M π _).continuous)]
  have hh := rough_integral (M := M) (π := π) μ
    (f := fun v => lin M π (next M π μ ψ) v-lin M π (next M π a ψ) v)
    ((lin M π _).continuous.sub (lin M π _).continuous) (r := η+lawGap M π a G μ) (s := 0)
    (fun v => by
      rw [lin_apply,lin_apply,← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      have h₁ := one_sum (hide_rough (M := M) (π := π) v).le (fun c => hG μ c v) (by positivity)
      linarith)
  linarith

theorem quad_swap (hM : Margins M d b ρ) (hK : 0 ≤ K) (a : Law L) {φ : L → L → C(Msg L,ℝ)}
    (h : ∀ c e, Soft K (φ c e)) {η : ℝ} (hη : 0 < η) : ∃ G : Finset C(Msg L,ℝ), ∀ μ : Law L,
      |∫ x, quadMean M π φ μ x ∂μ.toMeasure-∫ v, quad M π (next₂ M π a φ) v ∂μ.toMeasure| ≤
        inner₂ M π μ*(η+lawGap M π a G μ) := by
  obtain ⟨G,hG⟩ := next₂_net (π := π) hM hK a h hη
  refine ⟨G,fun μ => ?_⟩
  have hg := lawGap_nonneg (M := M) (π := π) a G μ
  rw [quadMean_swap,← integral_sub (compact_int (quad M π _).continuous)
    (compact_int (quad M π _).continuous)]
  have hh := rough_integral (M := M) (π := π) μ
    (f := fun v => quad M π (next₂ M π μ φ) v-quad M π (next₂ M π a φ) v)
    ((quad M π _).continuous.sub (quad M π _).continuous) (r := 0) (s := η+lawGap M π a G μ)
    (fun v => by
      have h₁ := two_sum (hide_rough (M := M) (π := π) v).le (hide_rough (M := M) (π := π) v).le
        (fun c e => hG μ c e v) (by positivity)
      rw [quad_apply,quad_apply]
      unfold form
      simp only [← Finset.sum_sub_distrib,← mul_sub]
      linarith)
  linarith

end Inside
end Visibility

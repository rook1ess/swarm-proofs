module
public import Visibility.RateStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Approximate fixed points that approach one law. After division by the square of
their distance the paired path entropy tends to zero for all words whose letters
belong to the support of the limit law.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
variable {L : Type*} [Fintype L]

/-- A family of side experiments, densities and pairs of laws. -/
structure Data (M : SBM L) (ι : Type*) where
  Y : ι → Type
  [fin : ∀ i, Fintype (Y i)]
  W : ∀ i, Side L (Y i)
  τ : ι → ℝ
  pos : ∀ i, 0 < τ i
  x : ι → M.Domain
  y : ι → M.Domain

attribute [instance] Data.fin

namespace Data
variable {M : SBM L} {ι : Type*} (S : Data M ι) {d : ℝ}

def diff (i : ι) : Dual L := gap (S.y i).val (S.x i).val

def dist (hd : 0 < d) (b r : ℝ) (i : ι) := radius (S.diff i) hd b r

def left (hd : 0 < d) (b r : ℝ) (i : ι) :=
  radius (errorMap M (S.W i) (S.pos i).le (S.x i).val) hd b r

def right (hd : 0 < d) (b r : ℝ) (i : ι) :=
  radius (errorMap M (S.W i) (S.pos i).le (S.y i).val) hd b r

/-- The difference divided by its size. -/
def hat (hd : 0 < d) (b r : ℝ) (i : ι) : Dual L := (S.dist hd b r i)⁻¹ • S.diff i

end Data

/-- The hypotheses of the limit argument. All errors are of smaller order than
the distance of the two laws. -/
structure Close {M : SBM L} {ι : Type*} (S : Data M ι) (U : Ultrafilter ι) {d : ℝ}
    (hd : 0 < d) (b r t : ℝ) (ξ : M.Domain) (e : ι → ℝ) : Prop where
  pos : ∀ i, 0 < S.dist hd b r i
  time : Tendsto S.τ U (𝓝 t)
  left : Tendsto S.x U (𝓝 ξ)
  right : Tendsto S.y U (𝓝 ξ)
  leftErr : Tendsto (fun i => S.left hd b r i/S.dist hd b r i) U (𝓝 0)
  rightErr : Tendsto (fun i => S.right hd b r i/S.dist hd b r i) U (𝓝 0)
  nonneg : ∀ i, 0 ≤ e i
  small : Tendsto (fun i => e i/S.dist hd b r i^2) U (𝓝 0)
  probe : ∀ i g, Box d b g → -e i ≤ S.diff i (lam g)
  energy : ∀ i, M.H (S.y i).val-M.H (S.x i).val ≤ e i

theorem real_limit {ι : Type*} (U : Ultrafilter ι) {f : ι → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    ∃ x, Tendsto f U (𝓝 x) := by
  have hm : ((U.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff,Ultrafilter.coe_map,mem_map]
    exact Filter.univ_mem' fun i => abs_le.mp (h i)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f) hm
  exact ⟨x,hx⟩

/-- Integrals of uniformly convergent functions against changing measures. -/
theorem uniform_mean {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {P : ι → Measure X}
    [∀ i, IsProbabilityMeasure (P i)] {F : ι → X → ℝ} {Φ : X → ℝ}
    (hF : ∀ i, Continuous (F i)) (hΦ : Continuous Φ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, |F i x-Φ x| ≤ ε) {c : ℝ}
    (hc : Tendsto (fun i => ∫ x, Φ x ∂P i) l (𝓝 c)) :
    Tendsto (fun i => ∫ x, F i x ∂P i) l (𝓝 c) := by
  have hz : Tendsto (fun i => (∫ x, F i x ∂P i)-∫ x, Φ x ∂P i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε)] with i hi
    rw [Real.dist_eq,sub_zero,← integral_sub (compact_int (hF i)) (compact_int hΦ)]
    have h := norm_integral_le_of_norm_le_const (μ := P i) (C := ε/2)
      (f := fun x => F i x-Φ x) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs];exact hi x)
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
    exact h.trans_lt (half_lt_self hε)
  have h := hz.add hc
  simpa only [sub_add_cancel,zero_add] using h

section
variable {M : SBM L} {d b r t : ℝ} {ι : Type*} {S : Data M ι} {U : Ultrafilter ι} {hd : 0 < d}
  {ξ : M.Domain} {e : ι → ℝ}

theorem Data.hat_kills (S : Data M ι) (hd : 0 < d) (b r : ℝ) (i : ι) : Kills (S.hat hd b r i) :=
  (kills_gap M (S.y i).property (S.x i).property).smul _

theorem Close.hat_radius (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 ≤ r) (i : ι) :
    radius (S.hat hd b r i) hd b r ≤ 1 := by
  have hp := h.pos i
  apply (radius_smul _ hd hb hr _).trans
  rw [abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_cancel₀ hp.ne').le

theorem Close.hat_pair (h : Close S U hd b r t ξ e) (i : ι) (F : PairTest L) :
    pair (S.hat hd b r i) (S.hat hd b r i) F =
      pair (S.diff i) (S.diff i) F/S.dist hd b r i^2 := by
  have h₁ (c : ℝ) (D E : Dual L) : pair (c • D) E F = c*pair D E F := rfl
  have h₂ (c : ℝ) (D E : Dual L) : pair D (c • E) F = c*pair D E F := by
    change D (partialMap (c • E) F) = c*D (partialMap E F)
    have he : partialMap (c • E) F = c • partialMap E F := by
      ext u
      rfl
    rw [he,map_smul,smul_eq_mul]
  unfold Data.hat
  rw [h₁,h₂]
  have := (h.pos i).ne'
  field_simp

theorem Close.moment_limit (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 ≤ r) :
    ∃ f : Moments L, ∀ k x, Tendsto (fun i => moments (S.hat hd b r i) k x) U (𝓝 (f k x)) := by
  have hh (k : ℕ) (x : Fin k → L) :
      ∃ c, Tendsto (fun i => moments (S.hat hd b r i) k x) U (𝓝 c) := by
    apply real_limit U (C := 1/d*r^k)
    intro i
    have h₁ := moments_tame (S.hat hd b r i) hd hb hr k
    have h₂ := Finset.single_le_sum (f := fun x : Fin k → L => |moments (S.hat hd b r i) k x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    apply h₂.trans (h₁.trans _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.hat_radius hb hr i) hd.le)
      (pow_nonneg (zero_le_one.trans hr) k)
  choose f hf using hh
  exact ⟨f,hf⟩

theorem law_tendsto {x : ι → M.Domain} {l : Filter ι} (h : Tendsto x l (𝓝 ξ)) :
    Tendsto (fun i => (x i).val) l (𝓝 ξ.val) :=
  continuous_subtype_val.continuousAt.tendsto.comp h

theorem Close.dist_zero (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (S.dist hd b r) U (𝓝 0) := by
  have h₁ := radius_weak hd hb hr (law_tendsto h.left)
  have h₂ := radius_weak hd hb hr (law_tendsto h.right)
  have hs := h₂.add h₁
  rw [add_zero] at hs
  refine squeeze_zero (fun _ => radius_nonneg _ hd hb hr.le) (fun i => ?_) hs
  have he : S.diff i = gap (S.y i).val ξ.val-gap (S.x i).val ξ.val := by
    unfold Data.diff gap;abel
  unfold Data.dist
  rw [he]
  exact radius_sub hd hb hr.le _ _

theorem Close.time_bound (h : Close S U hd b r t ξ e) (ht : 0 < t) :
    ∀ᶠ i in (U : Filter ι), t/2 ≤ S.τ i ∧ S.τ i ≤ 2*t :=
  (h.time.eventually (le_mem_nhds (half_lt_self ht))).and
    (h.time.eventually (ge_mem_nhds (by linarith)))

/-! The truncated laws of the family. -/

def Data.cut (S : Data M ι) (J : ℕ) (i : ι) : Law L :=
  thin M J (S.W i) (S.pos i).le (S.x i).val

def Data.cutMean (S : Data M ι) (J : ℕ) (i : ι) : Law L :=
  thinMean M J (S.W i) (S.pos i).le (S.x i).property (S.y i).property

def Data.cutLimit (S : Data M ι) (U : Ultrafilter ι) (J : ℕ) : Law L := (U.map (S.cut J)).lim

theorem cut_tendsto (S : Data M ι) (U : Ultrafilter ι) (J : ℕ) :
    Tendsto (S.cut J) U (𝓝 (S.cutLimit U J)) := (U.map (S.cut J)).le_nhds_lim

theorem Close.mean_tendsto (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (J : ℕ) :
    Tendsto (S.cutMean J) U (𝓝 (S.cutLimit U J)) := by
  apply weak_pair hd hb.le hr _ (cut_tendsto S U J)
  let C := thinCost J (2*t) b/(exp (-(2*t))*exp (-(2*t*b)))
  have hs := (h.dist_zero hb.le hr).const_mul C
  rw [mul_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ => radius_nonneg _ hd hb.le hr.le) ?_ hs
  filter_upwards [h.time_bound ht] with i hi
  apply mean_near hd hb hr
  intro s
  have hm := (S.x i).property
  have hn := (S.y i).property
  have h₁ := thin_lip M J (S.W i) hd hb.le hr.le hw (S.pos i).le hi.2 (chord_prior M hm hn s) hm
  apply h₁.trans
  have hC : 0 ≤ C := by
    have hb' := hd.trans hb
    have : 0 ≤ thinCost J (2*t) b := Finset.sum_nonneg fun _ _ => by positivity
    unfold C
    positivity
  exact mul_le_mul_of_nonneg_left (chord_near hd hb.le hr.le _ _ s) hC

/-! The averages over words vanish after division. -/

def Data.first (S : Data M ι) (J m : ℕ) (i : ι) :=
  ∫ q, |pair (action (S.x i).val) (S.diff i) (pathEntropy M q)| ∂draws (S.cut J i) m

def Data.second (S : Data M ι) (J m : ℕ) (i : ι) :=
  ∫ q, |pair (action (S.y i).val) (S.diff i) (pathEntropy M q)| ∂draws (S.cut J i) m

/-- The uniform limit of the normalized paired entropy. -/
theorem Close.pair_limit (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (m : ℕ) :
    ∃ Φ : Children L m → ℝ, Continuous Φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι),
      ∀ q, |pair (S.hat hd b r i) (S.hat hd b r i) (pathEntropy M q)-Φ q| ≤ ε := by
  obtain ⟨f,hf⟩ := h.moment_limit hb hr
  exact path_uniform M (R := 1) (fun i => S.hat_kills hd b r i) hd hb hr hs hw
    (h.hat_radius hb hr) (h.hat_radius hb hr) hf hf m

theorem Close.transfer (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (J m : ℕ) :
    Tendsto (fun i => ((∫ q, pair (S.diff i) (S.diff i) (pathEntropy M q)
        ∂draws (S.cut J i) (m+1))-∫ q, pair (S.diff i) (S.diff i) (pathEntropy M q)
          ∂mixedDraws (S.cutMean J i) (S.cut J i) m)/S.dist hd b r i^2) U (𝓝 0) := by
  obtain ⟨Φ,hc,hu⟩ := h.pair_limit hb.le hr.le hs hw (m+1)
  have hF (i) := pair_cont M (m := m+1) (S.hat hd b r i) (S.hat hd b r i)
  have h₁ : Tendsto (fun i => ∫ q, Φ q ∂draws (S.cut J i) (m+1)) U
      (𝓝 (∫ q, Φ q ∂draws (S.cutLimit U J) (m+1))) :=
    (draws_cont hc).continuousAt.tendsto.comp (cut_tendsto S U J)
  have h₂ : Tendsto (fun i => ∫ q, Φ q ∂mixedDraws (S.cutMean J i) (S.cut J i) m) U
      (𝓝 (∫ q, Φ q ∂draws (S.cutLimit U J) (m+1))) := by
    have hh := (mixed_cont (m := m) hc).continuousAt (x := (S.cutLimit U J,S.cutLimit U J))
      |>.tendsto.comp ((h.mean_tendsto ht hb hr hw J).prodMk_nhds (cut_tendsto S U J))
    rw [mixed_same _ hc] at hh
    exact hh
  have hh := (uniform_mean hF hc hu h₁).sub (uniform_mean hF hc hu h₂)
  rw [sub_self] at hh
  refine hh.congr fun i => ?_
  simp only [h.hat_pair,integral_div]
  rw [← sub_div]

/-- The constant of one step. -/
def stepFloor (t b : ℝ) := t/2*(exp (-(2*t))*exp (-(2*t*b)))

theorem Close.floor (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d ≤ b)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (J : ℕ) :
    ∀ᶠ i in (U : Filter ι), stepFloor t b ≤ S.τ i*thinMass M J (S.τ i) (S.x i).val := by
  have hb' := hd.trans_le hb
  filter_upwards [h.time_bound ht] with i hi
  apply mul_le_mul hi.1 _ (by positivity) (S.pos i).le
  apply le_trans _ (thin_mass_lower M J hd hw (S.pos i).le (S.x i).val)
  have h₁ : S.τ i*b ≤ 2*t*b := mul_le_mul_of_nonneg_right hi.2 hb'.le
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hi.2)) (exp_le_exp.mpr (neg_le_neg h₁))
    (exp_pos _).le (exp_pos _).le

theorem Close.residual_small (h : Close S U hd b r t ξ e) (m : ℕ) {ρ : ι → ℝ}
    (hρ : Tendsto (fun i => ρ i/S.dist hd b r i) U (𝓝 0)) :
    Tendsto (fun i => residualCost d b r (ρ i) (S.dist hd b r i) m/S.dist hd b r i^2) U (𝓝 0) := by
  have hh := hρ.const_mul (b^(m+1)*(pathCost d b r*(1/d*(1/d))))
  rw [mul_zero] at hh
  refine hh.congr fun i => ?_
  have hp := (h.pos i).ne'
  have hd' := hd.ne'
  unfold residualCost
  field_simp

theorem Close.words_vanish (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (J m : ℕ) :
    Tendsto (fun i => S.first J m i/S.dist hd b r i^2) U (𝓝 0) ∧
      Tendsto (fun i => S.second J m i/S.dist hd b r i^2) U (𝓝 0) := by
  have hκ : 0 < stepFloor t b := by unfold stepFloor;positivity
  have h₁ (m : ℕ) (i : ι) : 0 ≤ S.first J m i/S.dist hd b r i^2 :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
  have h₂ (m : ℕ) (i : ι) : 0 ≤ S.second J m i/S.dist hd b r i^2 :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
  induction m with
  | zero =>
    have hh := h.small.const_mul 6
    rw [mul_zero] at hh
    have hq (i : ι) : S.first J 0 i+S.second J 0 i ≤ 6*e i := by
      have hc (A : Dual L) := (pair_cont M (m := 0) A (S.diff i)).abs
      unfold Data.first Data.second
      rw [← integral_add (compact_int (hc _)) (compact_int (hc _))]
      have hx := integral_mono (μ := draws (S.cut J i) 0) (compact_int ((hc _).add (hc _)))
        (integrable_const (6*e i)) (fun q => start_bound M hd hw (S.x i).property
          (S.y i).property (h.nonneg i) (h.probe i) (h.energy i) q)
      rw [integral_const,probReal_univ,one_smul] at hx
      exact hx
    have hn (i : ι) : 0 ≤ S.first J 0 i := integral_nonneg fun _ => abs_nonneg _
    have hn' (i : ι) : 0 ≤ S.second J 0 i := integral_nonneg fun _ => abs_nonneg _
    constructor
    · refine squeeze_zero (h₁ 0) (fun i => ?_) hh
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hq i,hn' i]) (sq_nonneg _)
    · refine squeeze_zero (h₂ 0) (fun i => ?_) hh
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hq i,hn i]) (sq_nonneg _)
  | succ m ih =>
    obtain ⟨ihx,ihy⟩ := ih
    have hx : Tendsto (fun i => S.first J (m+1) i/S.dist hd b r i^2) U (𝓝 0) := by
      have hh := (((ihx.add (h.residual_small m h.leftErr)).add
        (h.small.const_mul (b^m))).const_mul (((J:ℝ)+1)/stepFloor t b)).add
          (h.small.const_mul (2*b^(m+1)))
      simp only [mul_zero,add_zero] at hh
      refine squeeze_zero' (Eventually.of_forall (h₁ (m+1))) ?_ hh
      filter_upwards [h.floor ht hb.le hw J] with i hi
      have hq := first_step M J (S.W i) hd hb.le hr.le hs hw (S.pos i).le (S.x i).property
        (S.y i).property (h.nonneg i) (h.probe i) hκ hi (m := m)
      have hp : 0 < S.dist hd b r i^2 := pow_pos (h.pos i) 2
      have hv := div_le_div_of_nonneg_right hq hp.le
      apply hv.trans_eq
      unfold Data.first Data.left Data.dist Data.cut Data.diff
      ring
    refine ⟨hx,?_⟩
    have hh := (((hx.add (((ihy.add (h.residual_small m h.rightErr)).add
      (h.small.const_mul (b^m))).const_mul (1/stepFloor t b))).add
        (h.small.const_mul (2*b^(m+1)))).add (h.transfer ht hb hr hs hw J m))
    simp only [mul_zero,add_zero] at hh
    refine squeeze_zero' (Eventually.of_forall (h₂ (m+1))) ?_ hh
    filter_upwards [h.floor ht hb.le hw J] with i hi
    have hq := second_step M J (S.W i) hd hb.le hr.le hs hw (S.pos i).le (S.x i).property
      (S.y i).property (h.nonneg i) (h.probe i) hκ hi (m := m)
    have hp : 0 < S.dist hd b r i^2 := pow_pos (h.pos i) 2
    have hv := div_le_div_of_nonneg_right hq hp.le
    apply hv.trans_eq
    unfold Data.first Data.second Data.right Data.dist Data.cut Data.cutMean Data.diff
    ring

end

end Rate
end Visibility

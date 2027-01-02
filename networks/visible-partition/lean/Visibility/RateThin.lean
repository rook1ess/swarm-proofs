module
public import Visibility.ClockRule
public import Visibility.InsertedAverage
public import Visibility.JensenRadius
public import Visibility.EntropyTilt

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The law of a vertex message when the vertex has at most J children. Giving the
vertex one more child costs at most a factor J+1, which is what makes the
second-order estimates stable when one more letter is added to a path.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered
variable {L : Type*} [Fintype L] (M : SBM L) {d b r t : ℝ} {μ ν : Law L} (J : ℕ)
  {f : C(Msg L,ℝ)}

/-! Weak convergence from convergence in the norm. -/

section
variable {ι : Type*} {l : Filter ι} {m n : ι → Law L}

theorem weak_of_radius (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (h : Tendsto (fun i => radius (gap (m i) ν) hd b r) l (𝓝 0)) : Tendsto m l (𝓝 ν) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let α := (U.map m).lim
  have hα : Tendsto m (U : Filter ι) (𝓝 α) := (U.map m).le_nhds_lim
  have h₁ : Tendsto (fun i => radius (gap (m i) ν) hd b r) (U : Filter ι)
      (𝓝 (radius (gap α ν) hd b r)) :=
    radius_tendsto hd hb hr (fun _ => gap_norm _ _) fun f =>
      ((Star.eval_cont f).continuousAt.tendsto.comp hα).sub_const (Star.eval f ν)
  have he := separates hd hb hr.le (tendsto_nhds_unique h₁ (h.mono_left hU))
  rw [← he]
  exact hα

theorem weak_pair (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (h : Tendsto (fun i => radius (gap (m i) (n i)) hd b r) l (𝓝 0))
    (hn : Tendsto n l (𝓝 ν)) : Tendsto m l (𝓝 ν) := by
  apply weak_of_radius hd hb hr
  have hs := h.add (radius_weak hd hb hr hn)
  rw [add_zero] at hs
  refine squeeze_zero (fun _ => radius_nonneg _ hd hb hr.le) (fun i => ?_) hs
  have he : gap (m i) ν = gap (m i) (n i)+gap (n i) ν := by unfold gap;abel
  rw [he]
  exact radius_add hd hb hr.le _ _
end

/-! The truncated law. -/

def thinMass (t : ℝ) (μ : Law L) :=
  ∑ k : Fin (J+1), pois t k*∫ v, M.mass t v ∂draws μ k

theorem mass_mean_pos (t : ℝ) (μ : Law L) (k : ℕ) : 0 < ∫ v, M.mass t v ∂draws μ k := by
  have : Nonempty (Children L k) := ⟨fun _ => M.centre⟩
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (M.mass_cont (k := k) t).continuousOn
  have h := integral_mono (μ := draws μ k) (integrable_const (M.mass t v))
    (compact_int (M.mass_cont t)) (fun w => hv (Set.mem_univ w))
  rw [integral_const,probReal_univ,one_smul] at h
  exact (M.mass_pos t v).trans_le h

theorem thin_mass_pos (ht : 0 ≤ t) : 0 < thinMass M J t μ := by
  have hn (k : Fin (J+1)) : 0 ≤ pois t k*∫ v, M.mass t v ∂draws μ k :=
    mul_nonneg (pois_nonneg ht _) (mass_mean_pos M t μ k).le
  refine Finset.sum_pos' (fun k _ => hn k) ⟨0,Finset.mem_univ _,mul_pos ?_ (mass_mean_pos M t μ _)⟩
  simp [pois,exp_pos]

def bareThin (ht : 0 ≤ t) (μ : Law L) : Law L :=
  ⟨Measure.sum (fun k : Fin (J+1) =>
      ENNReal.ofReal (pois t k/thinMass M J t μ) • M.tilt t μ k),by
    have hp := thin_mass_pos M J ht (μ := μ)
    have hn (k : Fin (J+1)) : 0 ≤ pois t k/thinMass M J t μ := div_nonneg (pois_nonneg ht _) hp.le
    rw [isProbabilityMeasure_iff,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,M.tilt_total,smul_eq_mul,← ENNReal.ofReal_mul (hn _)]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (hn k) (mass_mean_pos M t μ k).le)]
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (thinMass M J t μ/thinMass M J t μ) = 1
    rw [div_self hp.ne',ENNReal.ofReal_one]⟩

theorem bare_eval (ht : 0 ≤ t) (μ : Law L) {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(bareThin M J ht μ).toMeasure =
      (∑ k : Fin (J+1), pois t k*∫ v, M.test t g v ∂draws μ k)/thinMass M J t μ := by
  have hp := thin_mass_pos M J ht (μ := μ)
  have hn (k : Fin (J+1)) : 0 ≤ pois t k/thinMass M J t μ := div_nonneg (pois_nonneg ht _) hp.le
  have hi : Integrable g (bareThin M J ht μ).toMeasure := compact_int hg
  change ∫ u, g u ∂Measure.sum (fun k : Fin (J+1) =>
    ENNReal.ofReal (pois t k/thinMass M J t μ) • M.tilt t μ k) = _
  change Integrable g (Measure.sum (fun k : Fin (J+1) =>
    ENNReal.ofReal (pois t k/thinMass M J t μ) • M.tilt t μ k)) at hi
  rw [integral_sum_measure hi,tsum_fintype,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hn k),smul_eq_mul,M.tilt_int t μ _ hg]
  ring

variable {Y : Type*} [Fintype Y] (W : Side L Y)

def thin (ht : 0 ≤ t) (μ : Law L) : Law L := W.fuse (bareThin M J ht μ)

def thinSum (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) :=
  ∑ k : Fin (J+1), pois t k*layer M W t f μ k

theorem thin_eval (ht : 0 ≤ t) (μ : Law L) (f : C(Msg L,ℝ)) :
    Star.eval f (thin M J W ht μ) = thinSum M J W t f μ/thinMass M J t μ := by
  rw [Star.eval,thin,W.fuse_eval _ f.continuous,bare_eval M J ht μ (W.test_cont f.continuous)]
  rfl

theorem thin_sum_cont (t : ℝ) (f : C(Msg L,ℝ)) : Continuous (thinSum M J W t f) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (draws_cont (M.test_cont t (W.kernelTest f).continuous))

theorem mass_pivot (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) (k : ℕ) :
    Pivot μ ν (fun v : Children L (k+1) => M.mass t v) (fun _ => 0) := by
  intro i v
  have h {ρ : Law L} (hr : M.HasPrior ρ) : ∫ u, M.mass t (insertChild i u v) ∂ρ.toMeasure =
      ∑ a, M.star t a v*M.degree a := by
    simp only [SBM.mass,M.star_insert]
    rw [integral_finsetSum _ (fun a _ => (compact_int (M.field_cont a)).const_mul _)]
    simp only [integral_const_mul,M.field_mean hr]
  rw [h hn,h hm,sub_self]

theorem mass_mean_const (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) (k : ℕ) :
    ∫ v, M.mass t v ∂draws μ k = ∫ v, M.mass t v ∂draws ν k := by
  cases k with
  | zero =>
    have he : draws μ 0 = draws ν 0 := by
      unfold draws
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
  | succ k =>
    have h := product_increment (M.mass_cont t) continuous_const (mass_pivot M hm hn t k)
    simp only [integral_zero,mul_zero] at h
    exact (sub_eq_zero.mp h).symm

theorem thin_mass_const (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) :
    thinMass M J t μ = thinMass M J t ν := by
  unfold thinMass
  exact Finset.sum_congr rfl fun k _ => by rw [mass_mean_const M hm hn]

theorem thin_mass_lower (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t)
    (μ : Law L) : exp (-t)*exp (-(t*b)) ≤ thinMass M J t μ := by
  have hn (k : Fin (J+1)) : 0 ≤ pois t k*∫ v, M.mass t v ∂draws μ k :=
    mul_nonneg (pois_nonneg ht _) (mass_mean_pos M t μ k).le
  have h₀ : pois t ((0:Fin (J+1)):ℕ)*∫ v, M.mass t v ∂draws μ ((0:Fin (J+1)):ℕ) ≤
      thinMass M J t μ :=
    Finset.single_le_sum (f := fun k : Fin (J+1) => pois t k*∫ v, M.mass t v ∂draws μ k)
      (fun k _ => hn k) (Finset.mem_univ 0)
  apply le_trans _ h₀
  have hp : pois t ((0:Fin (J+1)):ℕ) = exp (-t) := by simp [pois]
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h := integral_mono (μ := draws μ ((0:Fin (J+1)):ℕ))
    (integrable_const (exp (-(t*b))*d^((0:Fin (J+1)):ℕ)))
    (compact_int (M.mass_cont t)) (M.mass_lower ht hd hw)
  rw [integral_const,probReal_univ,one_smul] at h
  simpa using h

theorem thin_mass_le (ht : 0 ≤ t) (hm : M.HasPrior μ) : thinMass M J t μ ≤ 1 := by
  have h := (M.mass_moment hm t).sum
  unfold thinMass
  rw [Fin.sum_univ_eq_sum_range (fun k => pois t k*∫ v, M.mass t v ∂draws μ k) (J+1)]
  exact sum_le_hasSum _ (fun k _ => mul_nonneg (pois_nonneg ht _) (mass_mean_pos M t μ k).le) h

/-! One more child. -/

theorem layer_next (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (k : ℕ) :
    layer M W t (extra M μ f) μ k = layer M W t f μ (k+1) := by
  unfold layer
  rw [first_out μ (M.test_cont t (W.kernelTest f).continuous)]
  simp only [inserted_average]

theorem thin_extra (ht : 0 ≤ t) (hm : M.HasPrior μ) (hf : ∀ u, 0 ≤ f u) :
    t*thinSum M J W t (extra M μ f) μ ≤ (J+1)*Star.eval f (W.update M ht hm) := by
  have hs := layer_sum M W ht hm f
  have hn (k : ℕ) : 0 ≤ pois t k*layer M W t f μ k :=
    mul_nonneg (pois_nonneg ht k) (layer_nonneg M W hf t μ k)
  have h₁ (k : Fin (J+1)) : t*(pois t k*layer M W t (extra M μ f) μ k) ≤
      ((J:ℝ)+1)*(pois t (k+1)*layer M W t f μ (k+1)) := by
    rw [layer_next,← mul_assoc,← pois_next,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have h₂ : ∑ k : Fin (J+1), pois t (k+1)*layer M W t f μ (k+1) ≤
      Star.eval f (W.update M ht hm) := by
    have h₀ : ∑ k : Fin (J+1), pois t (k+1)*layer M W t f μ (k+1) =
        ∑ k ∈ Finset.range (J+1), pois t (k+1)*layer M W t f μ (k+1) :=
      Fin.sum_univ_eq_sum_range (fun k => pois t (k+1)*layer M W t f μ (k+1)) (J+1)
    rw [h₀]
    have hx := sum_le_hasSum (Finset.range (J+1+1)) (fun k _ => hn k) hs
    rw [Finset.sum_range_succ'] at hx
    have hz := hn 0
    linarith only [hx,hz]
  rw [thinSum,Finset.mul_sum]
  apply (Finset.sum_le_sum fun k _ => h₁ k).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem thin_chord_cont (t : ℝ) (f : C(Msg L,ℝ)) (μ ν : Law L) :
    Continuous fun s => thinSum M J W t f (chord μ ν s) :=
  (thin_sum_cont M J W t f).comp (chord_cont μ ν)

theorem interval_int {g : ℝ → ℝ} (hg : Continuous g) : Integrable g interval :=
  hg.integrableOn_Icc

theorem thin_diff (ht : 0 ≤ t) (_hm : M.HasPrior μ) (hn : M.HasPrior ν) (hf : ∀ u, 0 ≤ f u) :
    t*(∫ s, thinSum M J W t (childDiff M μ ν f) (chord μ ν s) ∂interval) ≤
      Star.eval f (W.update M ht hn) := by
  have hs := layer_sum M W ht hn f
  have hp (ρ : Law L) (k : ℕ) : 0 ≤ pois t k*layer M W t f ρ k :=
    mul_nonneg (pois_nonneg ht k) (layer_nonneg M W hf t ρ k)
  have hc (k : ℕ) : Continuous fun s =>
      pois t k*layer M W t (childDiff M μ ν f) (chord μ ν s) k :=
    continuous_const.mul ((draws_cont
      (M.test_cont t (W.kernelTest (childDiff M μ ν f)).continuous)).comp (chord_cont μ ν))
  have h₁ (k : Fin (J+1)) :
      t*(∫ s, pois t k*layer M W t (childDiff M μ ν f) (chord μ ν s) k ∂interval) ≤
        pois t (k+1)*layer M W t f ν (k+1) := by
    have h := poisson_increment (t := t) (M.test_cont t (W.kernelTest f).continuous)
      (M.test_cont t (W.kernelTest (childDiff M μ ν f)).continuous)
      (action_pivot M W μ ν f t k)
    have hz := hp μ (k+1)
    change pois t (k+1)*layer M W t f ν (k+1)-pois t (k+1)*layer M W t f μ (k+1) =
      t*(∫ s, pois t k*layer M W t (childDiff M μ ν f) (chord μ ν s) k ∂interval) at h
    linarith only [h,hz]
  have h₂ : ∑ k : Fin (J+1), pois t (k+1)*layer M W t f ν (k+1) ≤
      Star.eval f (W.update M ht hn) := by
    have h₀ : ∑ k : Fin (J+1), pois t (k+1)*layer M W t f ν (k+1) =
        ∑ k ∈ Finset.range (J+1), pois t (k+1)*layer M W t f ν (k+1) :=
      Fin.sum_univ_eq_sum_range (fun k => pois t (k+1)*layer M W t f ν (k+1)) (J+1)
    rw [h₀]
    have hx := sum_le_hasSum (Finset.range (J+1+1)) (fun k _ => hp ν k) hs
    rw [Finset.sum_range_succ'] at hx
    have hz := hp ν 0
    linarith only [hx,hz]
  unfold thinSum
  rw [integral_finsetSum Finset.univ (fun (k : Fin (J+1)) _ => interval_int (hc k)),
    Finset.mul_sum]
  exact (Finset.sum_le_sum fun k _ => h₁ k).trans h₂

/-! Average of the truncated laws along a chord. -/

theorem thin_family (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    WeakFamily interval fun s => thin M J W ht (chord μ ν s) := by
  intro f
  have he : (fun s => Star.eval f (thin M J W ht (chord μ ν s))) =
      fun s => thinSum M J W t f (chord μ ν s)/thinMass M J t μ := by
    funext s
    rw [thin_eval,thin_mass_const M J (chord_prior M hm hn s) hm]
  rw [he]
  exact interval_int ((thin_chord_cont M J W t f μ ν).div_const _)

def thinMean (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) : Law L :=
  (thin_family M J W ht hm hn).mean

theorem thin_mean_eval (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (f : C(Msg L,ℝ)) :
    Star.eval f (thinMean M J W ht hm hn) =
      (∫ s, thinSum M J W t f (chord μ ν s) ∂interval)/thinMass M J t μ := by
  rw [thinMean,WeakFamily.eval,← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [thin_eval,thin_mass_const M J (chord_prior M hm hn s) hm]

def thinCost (J : ℕ) (T b : ℝ) := ∑ k : Fin (J+1), (2:ℝ)^(k:ℕ)*(exp T*b^(k:ℕ))

theorem thin_lip (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t) {T : ℝ} (hT : t ≤ T)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    radius (gap (thin M J W ht μ) (thin M J W ht ν)) hd b r ≤
      thinCost J T b/(exp (-T)*exp (-(T*b)))*radius (gap μ ν) hd b r := by
  have hb' := hd.trans_le hb
  have hR := radius_nonneg (gap μ ν) hd hb hr
  have hz : 0 < exp (-T)*exp (-(T*b)) := by positivity
  have hC : 0 ≤ thinCost J T b := Finset.sum_nonneg fun _ _ => by positivity
  have hZ : exp (-T)*exp (-(T*b)) ≤ thinMass M J t μ := by
    apply le_trans _ (thin_mass_lower M J hd hw ht μ)
    have h₁ : t*b ≤ T*b := mul_le_mul_of_nonneg_right hT hb'.le
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hT)) (exp_le_exp.mpr (neg_le_neg h₁))
      (exp_pos _).le (exp_pos _).le
  have hl : pushRate d b r ≤ r := by
    have hz' := div_nonneg hd.le hb'.le
    unfold pushRate Mixer.contraction
    nlinarith
  apply radius_le _ hd hb hr
  intro k g hg
  obtain ⟨F,hF,he⟩ := sheet_eq (gap (thin M J W ht μ) (thin M J W ht ν)) hd g k
  rw [he]
  have hv : gap (thin M J W ht μ) (thin M J W ht ν) (listTest hd g F) =
      (∑ j : Fin (J+1), pois t j*(layer M W t (listTest hd g F) μ j-
        layer M W t (listTest hd g F) ν j))/thinMass M J t μ := by
    change Star.eval _ (thin M J W ht μ)-Star.eval _ (thin M J W ht ν) = _
    rw [thin_eval,thin_eval,thin_mass_const M J hn hm,← sub_div]
    unfold thinSum
    rw [← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hq : |∑ j : Fin (J+1), pois t j*(layer M W t (listTest hd g F) μ j-
      layer M W t (listTest hd g F) ν j)| ≤
      thinCost J T b*(radius (gap μ ν) hd b r*r^k) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [thinCost,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have h := star_compress M W hd hb hr hw hg hF ht μ ν j
    have hp : pois t j ≤ 1 := by
      have := sum_le_hasSum {(j:ℕ)} (fun i _ => pois_nonneg ht i) (pois_total t)
      simpa using this
    have hpow := pow_le_pow_left₀ (push_pos hd hb hr).le hl k
    have hexp : exp t ≤ exp T := exp_le_exp.mpr hT
    rw [abs_mul,abs_of_nonneg (pois_nonneg ht _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) hp).trans
    apply h.trans
    rw [mul_assoc ((2:ℝ)^(j:ℕ)) (exp T*b^(j:ℕ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul (mul_le_mul_of_nonneg_right hexp (by positivity)) _
      (mul_nonneg hR (pow_nonneg (push_pos hd hb hr).le k)) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow hR
  rw [hv]
  have hZ' := hz.trans_le hZ
  rw [div_le_iff₀ hZ']
  apply (le_abs_self _).trans (hq.trans _)
  have h₁ : thinCost J T b ≤ thinCost J T b/(exp (-T)*exp (-(T*b)))*thinMass M J t μ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hz]
    exact mul_le_mul_of_nonneg_left hZ hC
  calc
    _ ≤ (thinCost J T b/(exp (-T)*exp (-(T*b)))*thinMass M J t μ)*
        (radius (gap μ ν) hd b r*r^k) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by ring

theorem chord_gap (μ ν : Law L) (s : ℝ) : gap (chord μ ν s) μ = clip s • gap ν μ := by
  ext f
  rw [gap_eval,chord_eval _ _ _ f.continuous,smul_apply,gap_eval,smul_eq_mul]
  ring

theorem radius_smul (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (c : ℝ) :
    radius (c • D) hd b r ≤ |c| * radius D hd b r := by
  apply radius_le _ hd hb hr
  intro k g hg
  have he : sheet (c • D) hd g k = |c| * sheet D hd g k := by
    unfold sheet
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [smul_apply,smul_eq_mul,abs_mul]
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sheet_peak D hd hb hr hg k) (abs_nonneg _)

theorem chord_near (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (μ ν : Law L) (s : ℝ) :
    radius (gap (chord μ ν s) μ) hd b r ≤ radius (gap ν μ) hd b r := by
  rw [chord_gap]
  apply (radius_smul _ hd hb hr _).trans
  have h₀ : 0 ≤ clip s := le_max_left _ _
  have h₁ : clip s ≤ 1 := max_le zero_le_one (min_le_right _ _)
  rw [abs_of_nonneg h₀]
  exact mul_le_of_le_one_left (radius_nonneg _ hd hb hr) h₁

/-- A mean of laws that are all near a given law is near that law. -/
theorem mean_near (hd : 0 < d) (hb : d < b) (hr : 1 < r) {m : ℝ → Law L}
    (h : WeakFamily (L := L) interval m) {ρ : Law L} {C : ℝ}
    (hC : ∀ s, radius (gap (m s) ρ) hd b r ≤ C) : radius (gap h.mean ρ) hd b r ≤ C := by
  have h₀ : 0 ≤ C := (radius_nonneg _ hd hb.le hr.le).trans (hC 0)
  have hh := WeakFamily.square hd hb hr h ρ (integrable_const (C^2)) (fun s => by
    rw [radius_symm hd hb.le hr.le]
    exact pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le) (hC s) 2)
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [radius_symm hd hb.le hr.le]
  exact le_of_sq_le_sq hh h₀

end Rate
end Visibility

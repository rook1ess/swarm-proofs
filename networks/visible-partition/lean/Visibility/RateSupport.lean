module
public import Visibility.RateVanish

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The truncated laws exhaust the support of the limit law. Hence the normalized
paired entropy vanishes for all words with letters in that support.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
variable {L : Type*} [Fintype L]

def tail (J : ℕ) (c : ℝ) := exp c-∑ k ∈ Finset.range (J+1), c^k/(k.factorial:ℝ)

theorem exp_sum (c : ℝ) : HasSum (fun k : ℕ => c^k/(k.factorial:ℝ)) (exp c) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp c

theorem tail_tendsto (c : ℝ) : Tendsto (fun J => tail J c) atTop (𝓝 0) := by
  have h := ((exp_sum c).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub (exp c)
  rw [sub_self] at h
  exact h

theorem tail_sum (J : ℕ) (c : ℝ) :
    HasSum (fun k : ℕ => c^(k+(J+1))/((k+(J+1)).factorial:ℝ)) (tail J c) :=
  (hasSum_nat_add_iff' (J+1)).mpr (exp_sum c)

theorem tail_mono (J : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) : tail J a ≤ tail J c :=
  hasSum_le (fun _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hc _) (Nat.cast_nonneg _))
    (tail_sum J a) (tail_sum J c)

section
variable (M : SBM L) {d b t : ℝ} {μ : Law L} (J : ℕ) {Y : Type*} [Fintype Y] (W : Side L Y)
  {f : C(Msg L,ℝ)}

theorem mass_tail (hb : 0 < b) (hw : ∀ i j, M.kernel i j ≤ b) (ht : 0 ≤ t) (hm : M.HasPrior μ) :
    1-thinMass M J t μ ≤ tail J (t*b) := by
  have h := (hasSum_nat_add_iff' (J+1)).mpr (M.mass_moment hm t).sum
  have he : thinMass M J t μ =
      ∑ k ∈ Finset.range (J+1), pois t k*∫ v, M.mass t v ∂draws μ k :=
    Fin.sum_univ_eq_sum_range (fun k => pois t k*∫ v, M.mass t v ∂draws μ k) (J+1)
  rw [he]
  refine hasSum_le (fun k => ?_) h (tail_sum J (t*b))
  have h₁ : ∫ v, M.mass t v ∂draws μ (k+(J+1)) ≤ exp t*b^(k+(J+1)) := by
    have hh := integral_mono (μ := draws μ (k+(J+1))) (compact_int (M.mass_cont t))
      (integrable_const _) (M.mass_upper hw ht)
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  apply (mul_le_mul_of_nonneg_left h₁ (pois_nonneg ht _)).trans_eq
  unfold pois
  rw [mul_pow,exp_neg]
  have := (exp_pos t).ne'
  field_simp

theorem test_le_one (hf : ∀ u, f u ≤ 1) (u : Msg L) : W.kernelTest f u ≤ 1 := by
  change ∑ y, W.weight y u*f (W.posterior y u) ≤ 1
  calc
    _ ≤ ∑ y, W.weight y u := Finset.sum_le_sum fun y _ =>
      mul_le_of_le_one_right (W.weight_pos y u).le (hf _)
    _ = 1 := W.total u

theorem cover_bound (ht : 0 ≤ t) (hm : M.HasPrior μ) (hf : ∀ u, f u ≤ 1) :
    Star.eval f (W.update M ht hm) ≤ thinSum M J W t f μ+(1-thinMass M J t μ) := by
  have h₁ := (hasSum_nat_add_iff' (J+1)).mpr (layer_sum M W ht hm f)
  have h₂ := (hasSum_nat_add_iff' (J+1)).mpr (M.mass_moment hm t).sum
  have e₁ : thinSum M J W t f μ =
      ∑ k ∈ Finset.range (J+1), pois t k*layer M W t f μ k :=
    Fin.sum_univ_eq_sum_range (fun k => pois t k*layer M W t f μ k) (J+1)
  have e₂ : thinMass M J t μ =
      ∑ k ∈ Finset.range (J+1), pois t k*∫ v, M.mass t v ∂draws μ k :=
    Fin.sum_univ_eq_sum_range (fun k => pois t k*∫ v, M.mass t v ∂draws μ k) (J+1)
  have h := hasSum_le (fun k => by
    apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht (k+(J+1)))
    apply integral_mono (compact_int (M.test_cont t (W.kernelTest f).continuous))
      (compact_int (M.mass_cont t))
    intro v
    exact mul_le_of_le_one_right (M.mass_pos t v).le (test_le_one W hf _)) h₁ h₂
  rw [e₁,e₂]
  linarith only [h]
end

variable {M : SBM L} {d b r t : ℝ} {ι : Type*} {S : Data M ι} {U : Ultrafilter ι} {hd : 0 < d}
  {ξ : M.Domain} {e : ι → ℝ}

def Data.image (S : Data M ι) (i : ι) : M.Domain :=
  ⟨(S.W i).update M (S.pos i).le (S.x i).property,
    (S.W i).update_prior M (S.pos i).le (S.x i).property⟩

theorem Close.left_zero (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (S.left hd b r) U (𝓝 0) := by
  have hh := h.leftErr.mul (h.dist_zero hb hr)
  rw [mul_zero] at hh
  exact hh.congr fun i => div_mul_cancel₀ _ (h.pos i).ne'

theorem Close.image_tendsto (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (fun i => (S.image i).val) U (𝓝 ξ.val) := by
  apply weak_pair hd hb hr _ (law_tendsto h.left)
  refine (h.left_zero hb hr).congr fun i => ?_
  unfold Data.left
  rw [error_gap M (S.W i) (S.pos i).le (S.x i).property,radius_symm hd hb hr.le]
  rfl

theorem Close.cover (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (J : ℕ) {f : C(Msg L,ℝ)}
    (hf : ∀ u, 0 ≤ f u) (hf' : ∀ u, f u ≤ 1) :
    Star.eval f ξ.val ≤ Star.eval f (S.cutLimit U J)+tail J (2*t*b) := by
  have hb' := hd.trans_le hb
  have h₁ := (Star.eval_cont f).continuousAt.tendsto.comp (h.image_tendsto hb hr)
  have h₂ := ((Star.eval_cont f).continuousAt.tendsto.comp (cut_tendsto S U J)).add_const
    (tail J (2*t*b))
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [h.time_bound ht] with i hi
  have hq := cover_bound M J (S.W i) (S.pos i).le (S.x i).property hf'
  have hZ := thin_mass_pos M J (S.pos i).le (μ := (S.x i).val)
  have hZ' := thin_mass_le M J (S.pos i).le (S.x i).property
  have hv := thin_eval M J (S.W i) (S.pos i).le (S.x i).val f
  have hn : 0 ≤ Star.eval f (S.cut J i) := integral_nonneg hf
  have he : thinSum M J (S.W i) (S.τ i) f (S.x i).val ≤ Star.eval f (S.cut J i) := by
    have hx : thinSum M J (S.W i) (S.τ i) f (S.x i).val =
        Star.eval f (S.cut J i)*thinMass M J (S.τ i) (S.x i).val := by
      unfold Data.cut
      rw [hv,div_mul_cancel₀ _ hZ.ne']
    rw [hx]
    exact mul_le_of_le_one_right hn hZ'
  have ht' := (mass_tail M J hb' (fun i j => (hw i j).2) (S.pos i).le (S.x i).property).trans
    (tail_mono J (mul_nonneg (S.pos i).le hb'.le) (mul_le_mul_of_nonneg_right hi.2 hb'.le))
  change Star.eval f ((S.W i).update M (S.pos i).le (S.x i).property) ≤
    Star.eval f (S.cut J i)+tail J (2*t*b)
  linarith only [hq,he,ht']

/-- A word with letters in the support of the limit is a limit of words with
letters in the supports of the truncated laws. -/
theorem Close.zero_closure (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {m : ℕ} {Φ : Children L m → ℝ} (hc : Continuous Φ)
    (hz : ∀ J q, (∀ j, q j ∈ (S.cutLimit U J).toMeasure.support) → Φ q = 0)
    {q : Children L m} (hq : ∀ j, q j ∈ ξ.val.toMeasure.support) : Φ q = 0 := by
  by_contra hne
  have ho : IsOpen {p | Φ p ≠ 0} := (isClosed_eq hc continuous_const).isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho q hne
  let f := fun j : Fin m => (⟨fun w => max 0 (1-dist w (q j)/ε),
    continuous_const.max (continuous_const.sub
      ((continuous_id.dist continuous_const).div_const ε))⟩ : C(Msg L,ℝ))
  have hf (j) (w) : 0 ≤ f j w := le_max_left _ _
  have hf' (j) (w) : f j w ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hε.le))
  have hp (j) : 0 < Star.eval (f j) ξ.val := by
    apply lt_of_le_of_ne (integral_nonneg (hf j))
    intro he
    have hx := zero_on_support (f j).continuous (hf j) he.symm (hq j)
    change max 0 (1-dist (q j) (q j)/ε) = 0 at hx
    rw [dist_self,zero_div,sub_zero,max_eq_right zero_le_one] at hx
    exact one_ne_zero hx
  have ha : ∀ᶠ J in atTop, ∀ j, tail J (2*t*b) < Star.eval (f j) ξ.val :=
    eventually_all.mpr fun j => (tail_tendsto (2*t*b)).eventually_lt_const (hp j)
  obtain ⟨J,hJ⟩ := ha.exists
  have hx (j) : ∃ w ∈ (S.cutLimit U J).toMeasure.support, dist w (q j) < ε := by
    by_contra! hh
    have he : Star.eval (f j) (S.cutLimit U J) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.support_mem_ae (μ := (S.cutLimit U J).toMeasure)] with w hw'
      have h₁ : 1 ≤ dist w (q j)/ε := (one_le_div hε).mpr (hh w hw')
      exact max_eq_left (by linarith only [h₁])
    have h₁ := h.cover ht hb hr hw J (hf j) (hf' j)
    rw [he,zero_add] at h₁
    exact (hJ j).not_ge h₁
  choose w hw₁ hw₂ using hx
  exact hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr hw₂)) (hz J w hw₁)

theorem Close.zero_words (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (m : ℕ) :
    ∃ Φ : Children L m → ℝ, Continuous Φ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι),
        ∀ q, |pair (S.hat hd b r i) (S.hat hd b r i) (pathEntropy M q)-Φ q| ≤ ε) ∧
      ∀ q, (∀ j, q j ∈ ξ.val.toMeasure.support) → Φ q = 0 := by
  obtain ⟨Φ,hc,hu⟩ := h.pair_limit hb.le hr.le hs hw m
  refine ⟨Φ,hc,hu,fun q hq => h.zero_closure ht hb.le hr hw hc ?_ hq⟩
  intro J p hp
  obtain ⟨hx,hy⟩ := h.words_vanish ht hb hr hs hw J m
  have hF (i) := (pair_cont M (m := m) (S.hat hd b r i) (S.hat hd b r i)).abs
  have h₁ : Tendsto (fun i => ∫ q, |Φ q| ∂draws (S.cut J i) m) U
      (𝓝 (∫ q, |Φ q| ∂draws (S.cutLimit U J) m)) :=
    (draws_cont hc.abs).continuousAt.tendsto.comp (cut_tendsto S U J)
  have h₂ := uniform_mean hF hc.abs (fun ε hε => (hu ε hε).mono fun i hi q =>
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hi q)) h₁
  have hh := hx.add hy
  rw [add_zero] at hh
  have h₃ : Tendsto (fun i => ∫ q, |pair (S.hat hd b r i) (S.hat hd b r i) (pathEntropy M q)|
      ∂draws (S.cut J i) m) U (𝓝 0) := by
    refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) hh
    have hp' : 0 < S.dist hd b r i^2 := pow_pos (h.pos i) 2
    have hA := (pair_cont M (m := m) (action (S.x i).val) (S.diff i)).abs
    have hB := (pair_cont M (m := m) (action (S.y i).val) (S.diff i)).abs
    rw [← add_div]
    unfold Data.first Data.second
    rw [← integral_add (compact_int hA) (compact_int hB),← integral_div]
    apply integral_mono (compact_int (hF i)) (compact_int ((hA.add hB).div_const _))
    intro q
    dsimp only
    rw [h.hat_pair,abs_div,abs_of_pos hp']
    apply div_le_div_of_nonneg_right _ hp'.le
    have hq' : pair (S.diff i) (S.diff i) (pathEntropy M q) =
        pair (action (S.y i).val) (S.diff i) (pathEntropy M q)-
          pair (action (S.x i).val) (S.diff i) (pathEntropy M q) := pair_sub_left _ _ _ _
    rw [hq',add_comm]
    exact abs_sub _ _
  have he := tendsto_nhds_unique h₂ h₃
  have hx := zero_on_support hc.abs (fun _ => abs_nonneg _) he (children_mem hp)
  exact abs_eq_zero.mp hx

end Rate
end Visibility

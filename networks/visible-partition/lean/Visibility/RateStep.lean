module
public import Visibility.RateScore
public import Visibility.ClockUpdate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Averages of the path scores over words drawn from the truncated law, and the
bound for words with one more letter.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
variable {L : Type*} [Fintype L] (M : SBM L) {d b r t e : ℝ} {μ ν : Law L} {D A : Dual L}
  {m : ℕ}

/-- Integrate an affine bound against a probability measure. -/
theorem mean_affine {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) {a c : ℝ} (h : ∀ x, f x ≤ a*g x+c) :
    ∫ x, f x ∂P ≤ a*(∫ x, g x ∂P)+c := by
  have hi := compact_int (μ := P) hg
  have he : ∫ x, (a*g x+c) ∂P = a*(∫ x, g x ∂P)+c := by
    rw [integral_add (hi.const_mul a) (integrable_const c),integral_const_mul,integral_const,
      probReal_univ,one_smul]
  rw [← he]
  exact integral_mono (compact_int hf) ((hi.const_mul a).add (integrable_const c)) h

theorem entropy_path_cont : Continuous (pathEntropy M (k := m)) := by
  have hv : Continuous fun z : Children L m × (Msg L × Msg L) => value M z.1 z.2.1 z.2.2 :=
    value_cont M continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
  let F : C(Children L m × (Msg L × Msg L),ℝ) :=
    ⟨fun z => Λ (value M z.1 z.2.1 z.2.2),
      ((continuous_mul_log.comp hv).sub hv).add continuous_const⟩
  exact F.curry.continuous

theorem pair_cont (A D : Dual L) :
    Continuous fun q : Children L m => pair A D (pathEntropy M q) :=
  (pair A D).continuous.comp (entropy_path_cont M)

/-- Words whose first letter has a law of its own. -/
def mixedDraws (α β : Law L) (m : ℕ) : Measure (Children L (m+1)) :=
  independent (Fin.cons (α := fun _ => Law L) α fun _ : Fin m => β)

instance mixed_probability (α β : Law L) (m : ℕ) : IsProbabilityMeasure (mixedDraws α β m) := by
  unfold mixedDraws
  infer_instance

theorem mixed_eval (α β : Law L) {f : Children L (m+1) → ℝ} (hf : Continuous f) :
    ∫ q, f q ∂mixedDraws α β m = ∫ q, ∫ w, f (prepend w q) ∂α.toMeasure ∂draws β m := by
  have h := separate_child (Fin.cons (α := fun _ => Law L) α fun _ : Fin m => β) 0 hf
  have he : (Fin.cons (α := fun _ => Law L) α fun _ : Fin m => β) ∘ (0:Fin (m+1)).succAbove =
      fun _ => β := by
    funext j
    simp [Fin.succAbove_zero]
  rw [he] at h
  have hi (u : Msg L) (v : Children L m) : insertChild 0 u v = prepend u v := by
    unfold insertChild prepend
    exact Fin.insertNth_zero' u v
  simp only [hi,Fin.cons_zero] at h
  exact h

theorem draws_eval (β : Law L) {f : Children L (m+1) → ℝ} (hf : Continuous f) :
    ∫ q, f q ∂draws β (m+1) = ∫ q, ∫ w, f (prepend w q) ∂β.toMeasure ∂draws β m :=
  draws_cons β m hf

theorem letter_cont (f : Children L (m+1) → ℝ) (hf : Continuous f) (α : Law L) :
    Continuous fun q : Children L m => ∫ w, f (prepend w q) ∂α.toMeasure := by
  let G : C(Children L m × Msg L,ℝ) :=
    ⟨fun p => f (prepend p.2 p.1),hf.comp (prepend_cont.comp
      (continuous_snd.prodMk continuous_fst))⟩
  exact (action α).continuous.comp G.curry.continuous

theorem mixed_cont {f : Children L (m+1) → ℝ} (hf : Continuous f) :
    Continuous fun p : Law L × Law L => ∫ q, f q ∂mixedDraws p.1 p.2 m := by
  have hp : Continuous fun p : Law L × Law L =>
      (Fin.cons (α := fun _ => Law L) p.1 fun _ : Fin m => p.2 : Fin (m+1) → Law L) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_fst
    · simpa only [Fin.cons_succ] using continuous_snd
  exact independent_cont hp hf

theorem mixed_same (β : Law L) {f : Children L (m+1) → ℝ} (hf : Continuous f) :
    ∫ q, f q ∂mixedDraws β β m = ∫ q, f q ∂draws β (m+1) := by
  rw [mixed_eval β β hf,draws_eval β hf]

theorem pair_lower (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (he : 0 ≤ e) (hp : ∀ g, Box d b g → -e ≤ D (lam g)) (μ : Law L) (q : Children L m) :
    -(b^m*e) ≤ pair (action μ) D (pathEntropy M q) := by
  have h := integral_mono (μ := μ.toMeasure) (integrable_const (-(b^m*e)))
    (compact_int (pull M D q).continuous) (pull_lower M hk hd hw he hp q)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem abs_lower {x c : ℝ} (hc : 0 ≤ c) (h : -c ≤ x) : |x| ≤ x+2*c := by
  rw [abs_le]
  constructor <;> linarith

/-- The effect of a residual on a path score. -/
def residualCost (d b r ρ a : ℝ) (m : ℕ) := b^(m+1)*(pathCost d b r*(ρ/d*(a/d)))

theorem residual_nonneg (hd : 0 < d) (hb : d ≤ b) (hs : pathRate d b r < 1) {ρ a : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (m : ℕ) : 0 ≤ residualCost d b r ρ a m := by
  have h₁ := hd.trans_le hb
  have h₂ := pathCost_nonneg (r := r) hd hb hs
  unfold residualCost
  positivity

variable (J : ℕ) {Y : Type*} [Fintype Y] (W : Side L Y)

section
variable (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hs : pathRate d b r < 1)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
  (he : 0 ≤ e) (hp : ∀ g, Box d b g → -e ≤ gap ν μ (lam g)) {κ : ℝ} (hκ : 0 < κ)
  (hκ' : κ ≤ t*thinMass M J t μ)

include hd hb hr hs hw in
/-- Replace an endpoint by its image under the operator. -/
theorem image_bound (hm : M.HasPrior μ) (D : Dual L) (q : Children L m) :
    pair (action (W.update M ht hm)) D (pathEntropy M q) ≤
      |pair (action μ) D (pathEntropy M q)|+
        residualCost d b r (radius (errorMap M W ht μ) hd b r) (radius D hd b r) m := by
  have h := path_bound (D := errorMap M W ht μ) (E := D) M (by
    rw [error_gap M W ht hm]
    exact kills_gap M hm (W.update_prior M ht hm)) hd hb hr hs hw q
  have hx : pair (errorMap M W ht μ) D (pathEntropy M q) =
      pair (action μ) D (pathEntropy M q)-pair (action (W.update M ht hm)) D (pathEntropy M q) := by
    rw [error_gap M W ht hm]
    exact pair_sub_left _ _ _ _
  rw [hx] at h
  have h₁ := (abs_le.mp h).1
  have h₂ := le_abs_self (pair (action μ) D (pathEntropy M q))
  unfold residualCost
  linarith only [h₁,h₂]

include hd hb hr hs hw hm hn he hp hκ hκ' in
theorem first_step :
    ∫ q, |pair (action μ) (gap ν μ) (pathEntropy M q)| ∂draws (thin M J W ht μ) (m+1) ≤
      (J+1)/κ*((∫ q, |pair (action μ) (gap ν μ) (pathEntropy M q)| ∂draws (thin M J W ht μ) m)+
        residualCost d b r (radius (errorMap M W ht μ) hd b r) (radius (gap ν μ) hd b r) m+
          b^m*e)+2*(b^(m+1)*e) := by
  let D := gap ν μ
  let θ := thin M J W ht μ
  have hk : Kills D := kills_gap M hn hm
  have hb' := hd.trans_le hb
  let B := residualCost d b r (radius (errorMap M W ht μ) hd b r) (radius D hd b r) m
  have hc : 0 ≤ b^(m+1)*e := by positivity
  have hc' : 0 ≤ b^m*e := by positivity
  have hJ : 0 ≤ ((J:ℝ)+1)/κ := by positivity
  have hf := (pair_cont M (m := m+1) (action μ) D).abs
  have hg := (pair_cont M (m := m) (action μ) D).abs
  have h (q : Children L m) :
      ∫ w, |pair (action μ) D (pathEntropy M (prepend w q))| ∂θ.toMeasure ≤
        (J+1)/κ*(|pair (action μ) D (pathEntropy M q)|+B+b^m*e)+2*(b^(m+1)*e) := by
    have hi : Continuous fun w => pair (action μ) D (pathEntropy M (prepend w q)) :=
      (pair_cont M (action μ) D).comp (prepend_cont.comp (continuous_id.prodMk continuous_const))
    have h₁ : ∫ w, |pair (action μ) D (pathEntropy M (prepend w q))| ∂θ.toMeasure ≤
        (∫ w, pair (action μ) D (pathEntropy M (prepend w q)) ∂θ.toMeasure)+2*(b^(m+1)*e) := by
      have hh := mean_affine (P := θ.toMeasure) (a := 1) (c := 2*(b^(m+1)*e)) hi.abs hi
        (fun w => by
          rw [one_mul]
          exact abs_lower hc (pair_lower M hk hd hw he hp μ (prepend w q)))
      rwa [one_mul] at hh
    have h₂ := letter_first M J W hk hd hw ht hm he hp q
    have he' : Star.eval (extra M μ (pull M D q)) θ =
        ∫ w, pair (action μ) D (pathEntropy M (prepend w q)) ∂θ.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun w => extra_pull M hk q w)
    rw [he'] at h₂
    have h₃ := image_bound M W hd hb hr hs hw ht hm D q
    have h₄ := pair_lower M hk hd hw he hp (W.update M ht hm) q
    let E := ∫ w, pair (action μ) D (pathEntropy M (prepend w q)) ∂θ.toMeasure
    let R := ((J:ℝ)+1)*(pair (action (W.update M ht hm)) D (pathEntropy M q)+b^m*e)
    have hR : 0 ≤ R := mul_nonneg (by positivity) (by linarith only [h₄])
    have h₅ : E ≤ R/κ := by
      rw [le_div_iff₀ hκ]
      by_cases hE : 0 ≤ E
      · calc
          _ ≤ E*(t*thinMass M J t μ) := mul_le_mul_of_nonneg_left hκ' hE
          _ = _ := mul_comm _ _
          _ ≤ _ := h₂
      · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hE).le hκ.le).trans hR
    have h₆ : R/κ ≤ (J+1)/κ*(|pair (action μ) D (pathEntropy M q)|+B+b^m*e) := by
      have hx : R/κ = (J+1)/κ*(pair (action (W.update M ht hm)) D (pathEntropy M q)+b^m*e) := by
        unfold R
        ring
      rw [hx]
      exact mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) hJ
    exact h₁.trans (add_le_add (h₅.trans h₆) le_rfl)
  rw [draws_eval θ hf]
  have hh := mean_affine (P := draws θ m) (a := (J+1)/κ)
    (c := (J+1)/κ*(B+b^m*e)+2*(b^(m+1)*e)) (letter_cont _ hf θ) hg
    (fun q => (h q).trans_eq (by ring))
  apply hh.trans_eq
  change _ = (J+1)/κ*((∫ q, |pair (action μ) D (pathEntropy M q)| ∂draws θ m)+B+b^m*e)+
    2*(b^(m+1)*e)
  ring

include hd hb hr hs hw hm hn he hp hκ hκ' in
theorem second_step :
    ∫ q, |pair (action ν) (gap ν μ) (pathEntropy M q)| ∂draws (thin M J W ht μ) (m+1) ≤
      (∫ q, |pair (action μ) (gap ν μ) (pathEntropy M q)| ∂draws (thin M J W ht μ) (m+1))+
      1/κ*((∫ q, |pair (action ν) (gap ν μ) (pathEntropy M q)| ∂draws (thin M J W ht μ) m)+
        residualCost d b r (radius (errorMap M W ht ν) hd b r) (radius (gap ν μ) hd b r) m+
          b^m*e)+2*(b^(m+1)*e)+
      ((∫ q, pair (gap ν μ) (gap ν μ) (pathEntropy M q) ∂draws (thin M J W ht μ) (m+1))-
        ∫ q, pair (gap ν μ) (gap ν μ) (pathEntropy M q)
          ∂mixedDraws (thinMean M J W ht hm hn) (thin M J W ht μ) m) := by
  let D := gap ν μ
  let θ := thin M J W ht μ
  let σ := thinMean M J W ht hm hn
  have hk : Kills D := kills_gap M hn hm
  have hb' := hd.trans_le hb
  let B := residualCost d b r (radius (errorMap M W ht ν) hd b r) (radius D hd b r) m
  have hc : 0 ≤ b^(m+1)*e := by positivity
  have hx := pair_cont M (m := m+1) (action μ) D
  have hy := pair_cont M (m := m+1) (action ν) D
  have hz := pair_cont M (m := m+1) D D
  have hg := (pair_cont M (m := m) (action ν) D).abs
  have h₁ : ∫ q, |pair (action ν) D (pathEntropy M q)| ∂draws θ (m+1) ≤
      (∫ q, |pair (action μ) D (pathEntropy M q)| ∂draws θ (m+1))+
        (∫ q, pair D D (pathEntropy M q) ∂draws θ (m+1))+2*(b^(m+1)*e) := by
    have h (q : Children L (m+1)) : |pair (action ν) D (pathEntropy M q)| ≤
        |pair (action μ) D (pathEntropy M q)|+pair D D (pathEntropy M q)+2*(b^(m+1)*e) := by
      have hq := abs_lower hc (pair_lower M hk hd hw he hp ν q)
      have hq' : pair D D (pathEntropy M q) = pair (action ν) D (pathEntropy M q)-
          pair (action μ) D (pathEntropy M q) := pair_sub_left _ _ _ _
      have hq'' := le_abs_self (pair (action μ) D (pathEntropy M q))
      linarith only [hq,hq',hq'']
    have hg' : Continuous fun q : Children L (m+1) =>
        |pair (action μ) D (pathEntropy M q)|+pair D D (pathEntropy M q) := hx.abs.add hz
    have hh := mean_affine (P := draws θ (m+1)) (a := 1) (c := 2*(b^(m+1)*e)) hy.abs hg'
      (fun q => by rw [one_mul];exact h q)
    rwa [one_mul,integral_add (compact_int hx.abs) (compact_int hz)] at hh
  have h₂ (q : Children L m) :
      ∫ w, pair D D (pathEntropy M (prepend w q)) ∂σ.toMeasure ≤
        1/κ*(|pair (action ν) D (pathEntropy M q)|+B+b^m*e) := by
    have hq := letter_second M J W hk hd hw ht hm hn he hp q
    have he' : Star.eval (childDiff M μ ν (pull M D q)) σ =
        ∫ w, pair D D (pathEntropy M (prepend w q)) ∂σ.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun w => diff_pull M hk q w)
    rw [he'] at hq
    have h₃ := image_bound M W hd hb hr hs hw ht hn D q
    have h₄ := pair_lower M hk hd hw he hp (W.update M ht hn) q
    let E := ∫ w, pair D D (pathEntropy M (prepend w q)) ∂σ.toMeasure
    let R := pair (action (W.update M ht hn)) D (pathEntropy M q)+b^m*e
    have hR : 0 ≤ R := by unfold R;linarith only [h₄]
    have h₅ : E ≤ R/κ := by
      rw [le_div_iff₀ hκ]
      by_cases hE : 0 ≤ E
      · calc
          _ ≤ E*(t*thinMass M J t μ) := mul_le_mul_of_nonneg_left hκ' hE
          _ = _ := mul_comm _ _
          _ ≤ _ := hq
      · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hE).le hκ.le).trans hR
    apply h₅.trans
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) (by positivity)
  have h₃ : ∫ q, pair D D (pathEntropy M q) ∂mixedDraws σ θ m ≤
      1/κ*((∫ q, |pair (action ν) D (pathEntropy M q)| ∂draws θ m)+B+b^m*e) := by
    rw [mixed_eval σ θ hz]
    have hh := mean_affine (P := draws θ m) (a := 1/κ) (c := 1/κ*(B+b^m*e))
      (letter_cont _ hz σ) hg (fun q => (h₂ q).trans_eq (by ring))
    apply hh.trans_eq
    ring
  change ∫ q, |pair (action ν) D (pathEntropy M q)| ∂draws θ (m+1) ≤
    (∫ q, |pair (action μ) D (pathEntropy M q)| ∂draws θ (m+1))+
      1/κ*((∫ q, |pair (action ν) D (pathEntropy M q)| ∂draws θ m)+B+b^m*e)+2*(b^(m+1)*e)+
      ((∫ q, pair D D (pathEntropy M q) ∂draws θ (m+1))-
        ∫ q, pair D D (pathEntropy M q) ∂mixedDraws σ θ m)
  linarith only [h₁,h₃]
end

/-- The empty word: both averages are controlled by the entropy difference. -/
theorem start_bound (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (he : 0 ≤ e)
    (hp : ∀ g, Box d b g → -e ≤ gap ν μ (lam g)) (hH : M.H ν-M.H μ ≤ e) (q : Children L 0) :
    |pair (action μ) (gap ν μ) (pathEntropy M q)|+
      |pair (action ν) (gap ν μ) (pathEntropy M q)| ≤ 6*e := by
  have hk : Kills (gap ν μ) := kills_gap M hn hm
  have h₀ (ρ σ : Law L) : pair (action ρ) (action σ) (pathEntropy M q) = M.coupling ρ σ := by
    change ∫ u, ∫ v, Λ (value M q u v) ∂σ.toMeasure ∂ρ.toMeasure =
      ∫ u, ∫ v, Λ (M.link u v) ∂σ.toMeasure ∂ρ.toMeasure
    have hv (u v : Msg L) : value M q u v = M.link u v := by
      change 1*M.link u v = _
      rw [one_mul]
    simp only [hv]
  have hx (ρ : Law L) : pair (action ρ) (gap ν μ) (pathEntropy M q) =
      M.coupling ρ ν-M.coupling ρ μ := by
    rw [← h₀,← h₀]
    exact pair_sub_right _ _ _ _
  have hs (ρ : Law L) : M.H ρ = M.coupling ρ ρ/2 := rfl
  have h₁ := abs_lower (by positivity) (pair_lower M hk hd hw he hp μ q)
  have h₂ := abs_lower (by positivity) (pair_lower M hk hd hw he hp ν q)
  rw [hx] at h₁ h₂ ⊢
  rw [hx]
  have hc := M.coupling_comm μ ν
  rw [hs,hs] at hH
  rw [pow_zero,one_mul] at h₁ h₂
  linarith only [h₁,h₂,hc,hH]

end Rate
end Visibility

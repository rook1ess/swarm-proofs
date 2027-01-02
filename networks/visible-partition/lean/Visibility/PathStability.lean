module
public import Visibility.PathNoise

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

open Ordered MarkFlow
variable {p : Children L k} {r : Msg L} {i a : L × L}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ}


/-- The size-biased increment of a single marked symbol controls the
corresponding column deviation. Neither endpoint of the path is averaged. -/
theorem coordinate_noise (hρ : 0 < ρ) (hr : ∀ a, ρ ≤ r.val a)
    (p : Children L k) (i : L × L) (a : L) :
    ((MarkFlow.scale L * ρ) * deviationAt M p i r (vertex a))^2 ≤
      total M p * gain noisy r (test M p i) := by
  have hh := item_lower M noisy p i r a
  rw [observe_deviation] at hh
  apply le_trans _ hh
  rw [mul_pow,mul_pow (MarkFlow.scale L * r.val a)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos (scale_pos L) hρ).le
      (mul_le_mul_of_nonneg_left (hr a) (scale_pos L).le) 2) (sq_nonneg _)

omit [Nonempty L] [DecidableEq L] in
theorem minor_deviation (p : Children L k) (a i : L × L) (r : Msg L) :
    minor M p a i = deviationAt M p i r (vertex a.1) * entry M p a.2 i.2 -
      deviationAt M p i r (vertex a.2) * entry M p a.1 i.2 := by
  unfold minor deviationAt column entry
  ring

theorem noise_product (hρ : 0 < ρ) (hr : ∀ a, ρ ≤ r.val a)
    (p : Children L k) (i : L × L) (a b : L) :
    ((MarkFlow.scale L * ρ) * deviationAt M p i r (vertex a) * entry M p b i.2)^2 ≤
      total M p ^ 3 * gain noisy r (test M p i) := by
  have hh := coordinate_noise M hρ hr p i a
  rw [mul_pow]
  apply (mul_le_mul hh (pow_le_pow_left₀ (entry_pos M p b i.2).le (entry_le M p b i.2) 2)
    (sq_nonneg _) ((sq_nonneg _).trans hh)).trans_eq
  ring

/-- One noisy observation dominates every normalized squared minor, with a
coefficient independent of the length and of all the intervening messages. -/
theorem noise_energy (hρ : 0 < ρ) (hr : ∀ a, ρ ≤ r.val a)
    (p : Children L k) (a i : L × L) :
    (MarkFlow.scale L * ρ)^2 * energy M p a i ≤ 4 * gain noisy r (test M p i) := by
  let X := (MarkFlow.scale L * ρ) * deviationAt M p i r (vertex a.1) * entry M p a.2 i.2
  let Y := (MarkFlow.scale L * ρ) * deviationAt M p i r (vertex a.2) * entry M p a.1 i.2
  have hx : X^2 ≤ total M p ^ 3 * gain noisy r (test M p i) :=
    noise_product M hρ hr p i a.1 a.2
  have hy : Y^2 ≤ total M p ^ 3 * gain noisy r (test M p i) :=
    noise_product M hρ hr p i a.2 a.1
  have he : MarkFlow.scale L * ρ * minor M p a i = X-Y := by
    rw [minor_deviation M p a i r]
    unfold X Y
    ring
  rw [energy,← mul_div_assoc,← mul_pow,he,div_le_iff₀ (pow_pos (total_pos M p) _)]
  linarith only [hx,hy,sq_nonneg (X+Y)]

variable {χ : Law L} {α : ℝ}

/-- A positive source of noisy observations in the exact difference equation.
The coefficient can depend on the two endpoints. -/
structure Source (t : ℝ) (μ ν χ : Law L) (α : ℝ) : Prop where
  time : 0 ≤ t
  order : Astra.Refines μ ν
  coeff : 0 < α
  step : ∀ {m : ℕ} (p : Children L m) (i a : L × L),
    t * Star.eval (childDiff M μ ν (test M p i)) χ +
      α * energy M p a i ≤ gap ν μ (test M p i)

def benefit (μ ν : Law L) (i : L × L) (p : Children L k) := gap ν μ (test M p i)

omit [Nonempty L] [DecidableEq L] in
theorem benefit_cont (μ ν : Law L) (i : L × L) :
    Continuous (benefit M μ ν i (k := k)) :=
  (gap ν μ).continuous.comp (test_cont M i)

omit [Nonempty L] [DecidableEq L] in
theorem child_benefit (μ ν : Law L) (i : L × L) (p : Children L k) (z : Msg L) :
    childDiff M μ ν (test M p i) z = benefit M μ ν i (prepend z p) := by
  have he : (childAction M (test M p i)).curry z = test M (prepend z p) i := by
    ext v
    exact (test_step M p i z v).symm
  change gap ν μ ((childAction M (test M p i)).curry z) = _
  rw [he]
  rfl

variable (hs : Source M t μ ν χ α)
include hs
omit [Nonempty L] [DecidableEq L] in

theorem Source.one_step (p : Children L k) (i a : L × L) :
    t * (∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure) +
      α * energy M p a i ≤ benefit M μ ν i p := by
  have hh := hs.step p i a
  unfold Star.eval at hh
  simp_rw [child_benefit] at hh
  exact hh

omit [Nonempty L] [DecidableEq L] in
theorem Source.monotone (p : Children L k) (i : L × L) :
    t * (∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure) ≤ benefit M μ ν i p :=
  (le_add_of_nonneg_right (mul_nonneg hs.coeff.le
    (energy_nonneg M p i i))).trans (Source.one_step M hs p i i)

omit [Nonempty L] [DecidableEq L] in
theorem Source.lower (p : Children L k) (i a : L × L) :
    α * energy M p a i ≤ benefit M μ ν i p := by
  have hp (z : Msg L) : 0 ≤ benefit M μ ν i (prepend z p) :=
    gap_positive hs.order _ (supported M _ _)
  exact (le_add_of_nonneg_left (mul_nonneg hs.time (integral_nonneg hp))).trans
    (Source.one_step M hs p i a)

omit [Nonempty L] [DecidableEq L] in
theorem Source.iterate (k : ℕ) (i : L × L) :
    t^k * (∫ p, benefit M μ ν i p ∂draws χ k) ≤
      benefit M μ ν i (Fin.elim0 : Children L 0) := by
  induction k with
  | zero =>
    have hh (p : Children L 0) : benefit M μ ν i p = benefit M μ ν i Fin.elim0 :=
      congrArg (benefit M μ ν i) (Subsingleton.elim _ _)
    rw [funext hh,integral_const,probReal_univ,one_smul,pow_zero,one_mul]
  | succ k ih =>
    rw [draws_cons χ k (benefit_cont M μ ν i),pow_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.time _)
    rw [← integral_const_mul]
    have hc : Continuous (Function.uncurry fun (p : Children L k) (z : Msg L) =>
        benefit M μ ν i (prepend z p)) :=
      (benefit_cont M μ ν i).comp (prepend_cont.comp (continuous_snd.prodMk continuous_fst))
    have hc' := continuous_parametric_integral_of_continuous (μ := χ.toMeasure) hc isCompact_univ
    rw [Measure.restrict_univ] at hc'
    exact integral_mono (compact_int (continuous_const.mul hc')) (compact_int (benefit_cont M μ ν i))
      (fun p => Source.monotone M hs p i)

omit [Nonempty L] [DecidableEq L] in
theorem Source.score_bound
    (k : ℕ) (a i : L × L) :
    α * score M t χ k a i ≤
      benefit M μ ν i (Fin.elim0 : Children L 0) := by
  have hp : Continuous (fun p : Children L k =>
      α * energy M p a i) :=
    continuous_const.mul (energy_cont M a i)
  have hq : Continuous (fun p : Children L k => benefit M μ ν i p) :=
    benefit_cont M μ ν i
  have hx := integral_mono (μ := draws χ k) (compact_int hp) (compact_int hq)
    (fun p => Source.lower M hs p i a)
  rw [integral_const_mul] at hx
  rw [score,moment,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hx (pow_nonneg hs.time _)).trans
  exact Source.iterate M hs k i

omit [DecidableEq L] in
/-- The noisy gain may vanish along a sequence of experiments. It need only
be positive for each member, since Bounded.limit supplies a new uniform bound. -/
theorem Source.bounded : Bounded M t χ := by
  let f := fun i => benefit M μ ν i (Fin.elim0 : Children L 0)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨f i / α,?_⟩
  intro k a l
  rw [le_div_iff₀' hs.coeff]
  exact (Source.score_bound M hs k a l).trans (hi l (Finset.mem_univ _))

omit hs

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

/-- Exact leaf differentiation and an increment of the experiment produce the
positive term used by the path iteration. -/
theorem source_of_noise (ht : 0 ≤ t) (hR : Rule M t K V) (hx : K x = x)
    (ho : Astra.Refines x.val y.val) (hρ : 0 < ρ) (hα : 0 < α)
    (hn : StrongNoise ρ α (K y).val y.val) :
    Source M t x.val y.val (meanLaw M hR.cont x y) (α * (MarkFlow.scale L * ρ)^2 / 4) := by
  refine ⟨ht,ho,div_pos (mul_pos hα (pow_pos (mul_pos (scale_pos L) hρ) 2)) (by norm_num),?_⟩
  intro k p i a
  have hn' := hn (test M p i) (supported M p i)
    ((MarkFlow.scale L * ρ)^2 * energy M p a i / 4)
    (div_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg M p a i)) (by norm_num))
    (fun r hr => (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr
      (noise_energy M hρ hr p a i))
  have hh := hR.child x y (test M p i)
  rw [hx] at hh
  rw [mean_law_eval M hR.cont,← hh]
  rw [gap_eval,gap_eval]
  rw [gap_eval] at hn'
  linarith only [hn']

theorem bounded_of_noise (ht : 0 ≤ t) (hR : Rule M t K V) (hx : K x = x)
    (ho : Astra.Refines x.val y.val) (hρ : 0 < ρ) (hα : 0 < α)
    (hn : StrongNoise ρ α (K y).val y.val) :
    Bounded M t (meanLaw M hR.cont x y) :=
  Source.bounded M (source_of_noise M ht hR hx ho hρ hα hn)

variable {Y J : Type*} [Fintype Y] [Fintype J] (W : Side L Y) (H : Side L J) {s z : ℝ}

/-- The two fixed points use the same graph operator and initial experiment.
Only the intensity of the revealing Poisson marks is increased. -/
theorem clock_bounded (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : s < z) (hH : reveals H)
    (hx : clock M W H ht s x = x) (hy : clock M W H ht z y = y)
    (ho : Astra.Refines x.val y.val) :
    Bounded M t (meanLaw M (clock_continuous M W H ht hs) x y) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : L × L => cross W p.1 p.2 p.2) Finset.univ_nonempty
  let C := max 1 (cross W p.1 p.2 p.2)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hW : MomentBound W C := fun i j => (hp (i,j) (Finset.mem_univ _)).trans (le_max_right _ _)
  obtain ⟨ρ,c,hρ,hc,h⟩ := uniform_noise M t z hC
  have hg := h W hW H hH t ht le_rfl y.property y.property
    (Astra.Refines.refl y.val) s z hs hz.le le_rfl
  change StrongNoise ρ ((z-s)*c) (clock M W H ht s y).val (clock M W H ht z y).val at hg
  rw [hy] at hg
  exact bounded_of_noise M ht (clock_rule M W H ht hs) hx ho hρ
    (mul_pos (sub_pos.mpr hz) hc) hg

end Walk
end Visibility

module
public import Visibility.TwoSamples

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}


variable {B F : X → ℝ}

theorem mean_square (hf : Integrable F P) (hi : Integrable B P)
    (h : ∀ i, F i ^ 2 ≤ B i) :
    (∫ i, F i ∂P)^2 ≤ ∫ i, B i ∂P := by
  let a := ∫ i, F i ∂P
  have he : ∀ i, 2*a*F i-a^2 ≤ B i :=
    fun i => by linarith only [sq_nonneg (F i-a),h i]
  have hm := integral_mono ((hf.const_mul (2*a)).sub (integrable_const (a^2))) hi he
  simp only [Pi.sub_apply,integral_sub (hf.const_mul (2*a)) (integrable_const (a^2)),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hm
  unfold a at hm
  linarith only [hm]

theorem centered_square {c : ℝ} (hf : Integrable F P) (hi : Integrable B P)
    (h : ∀ i, (c-F i)^2 ≤ B i) :
    (c-∫ i, F i ∂P)^2 ≤ ∫ i, B i ∂P := by
  have he := mean_square ((integrable_const c).sub hf) hi h
  simpa only [Pi.sub_apply,integral_sub (integrable_const c) hf,
    integral_const,probReal_univ,one_smul] using he

theorem WeakFamily.gap (h : WeakFamily P m) (ν : Law L) (F : C(Msg L,ℝ)) :
    ReplicaMetric.gap ν h.mean F = ∫ i, ReplicaMetric.gap ν (m i) F ∂P := by
  change Star.eval F ν-Star.eval F h.mean = ∫ i, Star.eval F ν-Star.eval F (m i) ∂P
  rw [h.eval,integral_sub (integrable_const _) (h F),integral_const,probReal_univ,one_smul]

include hb hr in
theorem WeakFamily.square (h : WeakFamily P m) (ν : Law L) (hi : Integrable B P)
    (he : ∀ i, radius (ReplicaMetric.gap ν (m i)) hd b r ^ 2 ≤ B i) :
    radius (ReplicaMetric.gap ν h.mean) hd b r ^ 2 ≤ ∫ i, B i ∂P := by
  have hp := integral_nonneg (μ := P) (fun i => (sq_nonneg _).trans (he i))
  apply le_trans _ (sq_sqrt hp).le
  apply pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le)
  apply radius_le _ hd hb.le hr.le
  intro k a ha
  let D := ReplicaMetric.gap ν h.mean
  obtain ⟨F,hF,eq⟩ := sheet_eq D hd a k
  let l := listTest hd a F
  have hu : ∀ i, (ReplicaMetric.gap ν (m i) l)^2 ≤ B i * (r^k)^2 := by
    intro i
    have hx := (sheet_test (ReplicaMetric.gap ν (m i)) hd a hF).trans
      (sheet_peak _ hd hb.le hr.le ha k)
    have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (he i) (sq_nonneg _))
  have hh := mean_square (F := fun i => ReplicaMetric.gap ν (m i) l)
    ((integrable_const (Star.eval l ν)).sub (h l)) (hi.mul_const ((r^k)^2)) hu
  change (∫ i, ReplicaMetric.gap ν (m i) l ∂P)^2 ≤ ∫ i, B i*(r^k)^2 ∂P at hh
  rw [← h.gap,integral_mul_const] at hh
  have hr' := zero_lt_one.trans hr
  rw [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hp]
  exact hh

end Ordered
end Visibility

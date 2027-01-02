module
public import Visibility.CommonWeights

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

variable [Nonempty L] {ρ A : ℝ}


omit [Nonempty L] in
theorem uniform_empty (T : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Set.Icc (0:ℝ) T, ∀ i, M.w t i ∈ Set.Icc ρ (exp T) := by
  obtain ⟨c,hc,hc'⟩ := Side.one_site_floor M
  obtain ⟨b,hb,hb'⟩ := M.bound
  refine ⟨c*exp (-(T*b)),by positivity,?_⟩
  intro t ht i
  have hu : M.degree i ≤ b :=
    (M.prior.expect_mono (fun a => hb' i a)).trans_eq (M.prior.expect_const b)
  constructor
  · apply mul_le_mul (hc' _) _ (exp_pos _).le (M.full _).le
    apply exp_le_exp.mpr
    linarith only [mul_le_mul ht.2 hu (M.degree_pos _).le (ht.1.trans ht.2),ht.1]
  · apply (mul_le_of_le_one_left (exp_pos _).le (Pin.weight_le M.prior i)).trans
    apply exp_le_exp.mpr
    linarith only [ht.2,mul_nonneg ht.1 (M.degree_pos i).le]

def childWeight (t : ℝ) (y : Y) (a : L) :=
  M.w t a*((W.kernel a).weight y/floorWeight W y)

theorem child_pos (t : ℝ) (y : Y) (a : L) : 0 < childWeight M W t y a :=
  mul_pos (M.w_pos t a) (div_pos (W.positive _ _) (floor_positive W _))

def childGram (t : ℝ) (y : Y) := gram M (child_pos M W t y)

theorem child_bounds (h : ∀ a, M.w t a ∈ Set.Icc ρ A) (y : Y)
    (hy : totalWeight W y ≤ cutoff L C*floorWeight W y) (a : L) :
    childWeight M W t y a ∈ Set.Icc ρ (A*cutoff L C) := by
  have hu := floor_positive W y
  have ha := M.w_pos t a
  have hl : 1 ≤ (W.kernel a).weight y/floorWeight W y :=
    (one_le_div hu).mpr (floor_le W a y)
  exact ⟨(h a).1.trans (le_mul_of_one_le_right ha.le hl),
    mul_le_mul (h a).2 ((div_le_iff₀ hu).mpr ((weight_le W a y).trans hy))
      (zero_le_one.trans hl) (ha.le.trans (h a).2)⟩

universe v

theorem weighted_square (T : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Set.Icc (0:ℝ) T,
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), ∀ {μ ν : Law L}, Astra.Refines μ ν → MomentBound W C →
    variation M μ ν ^ 2 ≤ K * ∑ y, floorWeight W y *
      pair (gap ν μ) (gap ν μ) (entropyPair (childGram M W t y)) := by
  obtain ⟨ρ,hp,h⟩ := uniform_empty M T
  obtain ⟨K,hK,he⟩ := gram_square M hp (exp T*cutoff L C)
  refine ⟨2*Fintype.card L*C*K,by positivity,?_⟩
  intro t ht Y _ W μ ν ho hw
  let F := fun y => pair (gap ν μ) (gap ν μ) (entropyPair (childGram M W t y))
  have hh := common_average W hw hc.le (fun y => K*F y)
    (fun y => mul_nonneg hK.le (pair_positive _ ho))
    (sq_nonneg (variation M μ ν)) (fun y hy =>
      he (childWeight M W t y) (child_bounds M W (h t ht) y hy) ho)
  rw [mul_assoc (2*Fintype.card L*C)]
  apply hh.trans_eq
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Ordered
end Visibility

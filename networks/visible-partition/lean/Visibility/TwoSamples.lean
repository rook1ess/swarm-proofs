module
public import Visibility.MarkLipschitz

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


def defect (ht : 0 ≤ t) (hd : 0 < d) (b r : ℝ) (x : M.Domain) (s : ℝ) :=
  radius (gap x.val (clockBP M W H ht x.property s)) hd b r

def jointSquare (hd : 0 < d) (b r : ℝ) (μ ν : Law L) (s z : ℝ) :=
  radius (gap ν μ) hd b r ^ 2 + (z-s)^2 + (H.average ν-H.average μ)^2

theorem joint_nonneg (μ ν : Law L) (s z : ℝ) :
    0 ≤ jointSquare H hd b r μ ν s z := by unfold jointSquare;positivity

include hb hr in
theorem joint_comm (μ ν : Law L) (s z : ℝ) :
    jointSquare H hd b r μ ν s z = jointSquare H hd b r ν μ z s := by
  rw [jointSquare,jointSquare,radius_symm hd hb.le hr.le]
  ring

theorem joint_scalar {x y z p q a c K g : ℝ} (hk : 0 < K)
    (h₁ : x^2+y^2 ≤ K*(g+(a+c)^2)) (h₂ : |z| ≤ p*x) (hq : q = (1+p^2)*K) :
    x^2+y^2+z^2 ≤ q*(g+2*(a^2+c^2)) := by
  subst q
  have he := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,mul_pow] at he
  have ht : x^2+y^2 ≤ K*(g+2*(a^2+c^2)) :=
    h₁.trans (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (a-c)]) hk.le)
  have hh := mul_le_mul_of_nonneg_left ht (sq_nonneg p)
  linarith only [ht,he,hh,mul_nonneg (sq_nonneg p) (sq_nonneg y)]

universe v
variable [Nonempty L] [DecidableEq L]
include hb hr hw

theorem two_samples (hR : Rich M) (hp : tailRate d b r < 1) (hH : reveals H)
    (T U : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ x y : M.Domain, ∀ s z : ℝ, s ∈ Set.Icc 0 U → z ∈ Set.Icc 0 U →
      orderedAt s z x.val y.val →
      jointSquare H hd b r x.val y.val s z ≤ K*(quadraticGap M x.val y.val +
        2*(defect M W H ht hd b r x s ^ 2 + defect M W H ht hd b r y z ^ 2)) := by
  obtain ⟨K,hK,h⟩ := ordered_quadratic.{v} M hd hb hr hw hR hp T U hc
  refine ⟨(1+markConstant H d r ^ 2)*K,by positivity,?_⟩
  intro Y _ W hW t ht ht' x y s z hs hz ho
  have hh (x y : M.Domain) (s z : ℝ) (ha : 0 ≤ s) (he : s ≤ z) (hu : z ≤ U)
      (hxy : Astra.Refines x.val y.val) :
      jointSquare H hd b r x.val y.val s z ≤ (1+markConstant H d r ^ 2)*K*
        (quadraticGap M x.val y.val +
          2*(defect M W H ht hd b r x s ^ 2 + defect M W H ht hd b r y z ^ 2)) := by
    rw [quadratic_gap_eq,add_comm (defect M W H ht hd b r x s ^ 2)]
    exact joint_scalar hK (h W hW H hH t ht ht' x.property y.property hxy s z ha he hu)
      (mark_lip H hd hb hr hxy) rfl
  rcases ho with ho|ho
  · exact hh x y s z hs.1 ho.1 hz.2 ho.2
  rw [joint_comm H hd hb hr,quadratic_gap_comm,add_comm (defect M W H ht hd b r x s ^ 2)]
  exact hh y x z s hz.1 ho.1 hs.2 ho.2

end Ordered
end Visibility

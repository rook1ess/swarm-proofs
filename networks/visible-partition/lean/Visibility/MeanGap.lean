module
public import Visibility.JointAverage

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


variable (p : WeakFamily P m) (hi : Integrable (fun i => M.H (m i)) P)
  {q a : X → ℝ}

include hi in
theorem jensen_nonneg (ho : ∀ i j, orderedAt (q i) (q j) (m i) (m j)) :
    0 ≤ jensenGap M p := by
  have hh (i : X) : 0 ≤ meanInteraction M p (m i) := by
    rw [← gap_mean M p hi]
    exact integral_nonneg fun j => quadratic_gap_nonneg M (ho j i)
  have hg : 0 ≤ ∫ i, meanInteraction M p (m i) ∂P := integral_nonneg fun i => hh i
  rw [interaction_mean M p hi] at hg
  linarith only [hg]

def smoothingCost (p : WeakFamily P m) (K : ℝ) (a : X → ℝ) (i : X) :=
  3*(K*(meanInteraction M p (m i) + 2*((∫ j, a j ∂P)+a i)))

include hi in
theorem smoothing_integrable (K : ℝ) (ha : Integrable a P) :
    Integrable (smoothingCost M p K a) P :=
  ((interaction_int M p hi).add (((integrable_const _).add ha).const_mul _)).const_mul _
    |>.const_mul _

include hi in
theorem smoothing_mean (K : ℝ) (ha : Integrable a P) :
    (∫ i, smoothingCost M p K a i ∂P) = 12*K*(jensenGap M p+(∫ j, a j ∂P)) := by
  have hx : Integrable (fun i => 2*((∫ j, a j ∂P)+a i)) P :=
    ((integrable_const _).add ha).const_mul _
  unfold smoothingCost
  rw [integral_const_mul,integral_const_mul,integral_add (interaction_int M p hi) hx,
    interaction_mean M p hi,integral_const_mul,integral_add (integrable_const _) ha,integral_const,
    probReal_univ,one_smul]
  ring

include hi hb hr in
theorem smoothing_point {K : ℝ} (ha : Integrable a P) (hq : Integrable q P)
    (h : ∀ i j, jointSquare H hd b r (m i) (m j) (q i) (q j) ≤
        K*(quadraticGap M (m i) (m j)+2*(a i+a j))) (j : X) :
    jointSquare H hd b r p.mean (m j) (∫ i, q i ∂P) (q j) ≤ smoothingCost M p K a j := by
  have hx : Integrable (fun i => 2*(a i+a j)) P := (ha.add (integrable_const _)).const_mul _
  have hy := gap_int M p hi (m j)
  have hv : Integrable (fun i => K*(quadraticGap M (m i) (m j)+2*(a i+a j))) P :=
    (hy.add hx).const_mul K
  have he := joint_average H hd hb hr p hq hv (m j) (q j) fun i => h i j
  rw [integral_const_mul,integral_add hy hx,gap_mean M p hi,integral_const_mul,
    integral_add ha (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact he

end Ordered
end Visibility

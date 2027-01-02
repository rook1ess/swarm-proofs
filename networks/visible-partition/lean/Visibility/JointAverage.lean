module
public import Visibility.JensenRadius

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


theorem WeakFamily.charge (p : WeakFamily P m) (H : Side L Z) :
    H.average p.mean = ∫ i, H.average (m i) ∂P := p.eval (costTest H)

include hb hr in
theorem joint_average (p : WeakFamily P m) {q B : X → ℝ} (hq : Integrable q P)
    (hi : Integrable B P) (ν : Law L) (z : ℝ)
    (he : ∀ i, jointSquare H hd b r (m i) ν (q i) z ≤ B i) :
    jointSquare H hd b r p.mean ν (∫ i, q i ∂P) z ≤ 3*(∫ i, B i ∂P) := by
  unfold jointSquare at he ⊢
  have hn (i : X) : radius (gap ν (m i)) hd b r ^ 2 ≤ B i :=
    le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _)) (he i)
  have hz (i : X) : (z-q i)^2 ≤ B i :=
    le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _))
      (sq_nonneg _)) (he i)
  have ha (i : X) : (H.average ν-H.average (m i))^2 ≤ B i :=
    le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) (he i)
  have hm := centered_square (F := fun i => H.average (m i)) (p (costTest H)) hi ha
  rw [← p.charge H] at hm
  linarith only [hm,centered_square hq hi hz,p.square hd hb hr ν hi hn]

def meanInteraction (p : WeakFamily P m) (ν : Law L) :=
  2*((∫ i, M.H (m i) ∂P)+M.H ν-M.coupling ν p.mean)

def jensenGap (M : SBM L) (p : WeakFamily P m) :=
  (∫ i, M.H (m i) ∂P)-M.H p.mean

theorem WeakFamily.couple (p : WeakFamily P m) (ν : Law L) :
    M.coupling p.mean ν = ∫ i, M.coupling (m i) ν ∂P :=
  p.eval ⟨M.probe ν,M.probe_cont ν⟩

omit [IsProbabilityMeasure P] in
theorem WeakFamily.couple_int (p : WeakFamily P m) (ν : Law L) :
    Integrable (fun i => M.coupling (m i) ν) P :=
  p ⟨M.probe ν,M.probe_cont ν⟩

variable (p : WeakFamily P m) (hi : Integrable (fun i => M.H (m i)) P)

include p hi in
theorem gap_int (ν : Law L) :
    Integrable (fun i => quadraticGap M (m i) ν) P :=
  ((hi.add (integrable_const _)).sub (p.couple_int M ν)).const_mul _

include hi in
theorem gap_mean (ν : Law L) :
    (∫ i, quadraticGap M (m i) ν ∂P) = meanInteraction M p ν := by
  unfold quadraticGap meanInteraction
  have ha : Integrable (fun i => M.H (m i)+M.H ν) P := hi.add (integrable_const _)
  rw [integral_const_mul,integral_sub ha (p.couple_int M ν),
    integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,← p.couple M ν,
    M.coupling_comm]

include hi in
theorem interaction_int : Integrable (fun i => meanInteraction M p (m i)) P :=
  (((integrable_const _).add hi).sub (p.couple_int M p.mean)).const_mul _

include hi in
theorem interaction_mean : (∫ i, meanInteraction M p (m i) ∂P) = 4*jensenGap M p := by
  unfold meanInteraction jensenGap
  have ha : Integrable (fun i => (∫ j, M.H (m j) ∂P)+M.H (m i)) P := (integrable_const _).add hi
  rw [integral_const_mul,integral_sub ha (p.couple_int M p.mean),
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,← p.couple M p.mean,
    M.H_coupling p.mean]
  ring

end Ordered
end Visibility

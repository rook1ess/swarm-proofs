module
public import Visibility.ClockMovement
public import Visibility.PairAnalytic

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


theorem pair_sub_right (D A B : Dual L) (F : PairTest L) :
    pair D (A-B) F = pair D A F - pair D B F := by
  have he : partialMap (A-B) F = partialMap A F - partialMap B F := rfl
  change D (partialMap (A-B) F) = D (partialMap A F) - D (partialMap B F)
  rw [he,map_sub]

theorem pair_sub_left (D A B : Dual L) (F : PairTest L) :
    pair (A-B) D F = pair A D F - pair B D F := rfl

theorem drift_scalar {G F Y N E A : ℝ} (hg : 0 ≤ G) (hn : 0 ≤ N)
    (he : 0 ≤ E) (ha : 0 ≤ A) (h₁ : F-G ≤ A*E*N) (h₂ : Y-F ≤ A*(N+E)*E) :
    F ≤ (1+2*A)*(G+E^2+N*E) ∧ Y ≤ (1+2*A)*(G+E^2+N*E) := by
  have he' := sq_nonneg E
  have h₃ := mul_nonneg ha he'
  have h₄ := mul_nonneg ha hg
  have h₅ := mul_nonneg hn he
  have h₆ := mul_nonneg ha h₅
  constructor <;> linarith only [h₁,h₂,he',h₃,h₄,h₅,h₆]

include hb hr hw

theorem pair_drift (hs : tailRate d b r < 1) {D A : Dual L} {E : ℝ}
    (hp : 0 ≤ pair D D (entropyPair M))
    (he : radius (A-D) hd b r ≤ E) :
    let X := (1+2*pairCost d b r)*(pair D D (entropyPair M) + E^2 + radius D hd b r*E)
    pair A D (entropyPair M) ≤ X ∧ pair A A (entropyPair M) ≤ X := by
  have hk := cost_nonneg hd hb.le hs
  have hn (B : Dual L) := radius_nonneg B hd hb.le hr.le
  have ht : radius A hd b r ≤ radius D hd b r + E :=
    sub_le_iff_le_add'.mp ((le_abs_self _).trans ((radius_change hd hb.le hr.le A D).trans he))
  apply drift_scalar hp (hn D) ((hn _).trans he) hk
  · rw [← pair_sub_left]
    apply (le_abs_self _).trans
    apply (pair_bound _ _ M hd hb.le hr.le hw hs).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hk) (hn _)
  · rw [← pair_sub_right]
    apply (le_abs_self _).trans
    apply (pair_bound _ _ M hd hb.le hr.le hw hs).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht hk) he (hn _)
      (mul_nonneg hk ((hn _).trans ht))

end Ordered
end Visibility

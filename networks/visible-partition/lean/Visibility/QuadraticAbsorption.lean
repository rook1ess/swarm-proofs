module
public import Visibility.PairDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}


theorem three_terms {K x y z u V : ℝ} (hx : 0 ≤ x) (h : x ≤ K*(y+z+u))
    (hv : y^2+z^2+u^2 ≤ V) :
    x^2+z^2 ≤ (3*K^2+1)*V := by
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow] at hs
  have ha : (y+z+u)^2 ≤ 3*V := by
    linarith only [hv,sq_nonneg (y-z),sq_nonneg (z-u),sq_nonneg (u-y)]
  have he := hs.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg K))
  linarith only [he,hv,sq_nonneg y,sq_nonneg u]

theorem absorption {K x z G E : ℝ} (hg : 0 ≤ G)
    (h : x^2+z^2 ≤ K*(G+E^2+x*E)) :
    x^2+z^2 ≤ (2*K+K^2)*(G+E^2) := by
  linarith only [h,sq_nonneg (x-K*E),sq_nonneg z,mul_nonneg (sq_nonneg K) hg]

theorem quadratic_absorption {K A B P : ℝ} (T : ℝ) 
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < P) :
    ∃ C : ℝ, 0 < C ∧
    ∀ x t V z E G F Y : ℝ, 0 ≤ x → 0 ≤ t → t ≤ T → 0 ≤ E → 0 ≤ G →
    x ≤ K*(t*V+z+E) → t*V^2 ≤ A*F → z^2 ≤ B*Y →
    F ≤ P*(G+E^2+x*E) ∧ Y ≤ P*(G+E^2+x*E) →
    x^2+z^2 ≤ C*(G+E^2) := by
  let J := |T| *A*P+B*P+1
  let D := (3*K^2+1)*J
  have hD : 0 < D := by unfold D J;positivity
  refine ⟨2*D+D^2,by positivity,?_⟩
  intro x t V z E G F Y hx ht ht' he hg h₁ h₂ h₃ h
  let R := G+E^2+x*E
  have hR : 0 ≤ R := by unfold R;positivity
  have hv : (t*V)^2 ≤ |T| *A*P*R := by
    calc
      _ = t*(t*V^2) := by ring
      _ ≤ |T| *(A*(P*R)) := mul_le_mul (ht'.trans (le_abs_self T))
        (h₂.trans (mul_le_mul_of_nonneg_left h.1 ha.le)) (by positivity) (abs_nonneg T)
      _ = _ := by ring
  have hz : z^2 ≤ B*P*R := (h₃.trans
    (mul_le_mul_of_nonneg_left h.2 hb.le)).trans_eq (mul_assoc B P R).symm
  have he' : E^2 ≤ R := by unfold R;linarith only [hg,mul_nonneg hx he]
  apply absorption hg (K := D)
  change _ ≤ (3*K^2+1)*J*R
  rw [mul_assoc]
  apply three_terms hx h₁
  unfold J
  linarith only [hv,hz,he']

end Ordered
end Visibility

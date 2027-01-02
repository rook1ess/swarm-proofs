module

public import Astra.VarianceSpan

@[expose] public section
noncomputable section
namespace Astra
open Grid Supply Binary Astra.Comp FiniteLaw

namespace Width
def bill (R C : ℝ) (k : ℕ) (a b : ℝ) :=
  1/R^2+Real.sqrt a+C*((R^2*b+k+(k*b)^2)/k^2)

theorem bill_nonneg (R : ℝ) {C a b : ℝ} (hc : 0 ≤ C) (k : ℕ) (hb : 0 ≤ b) :
    0 ≤ bill R C k a b := by unfold bill; positivity

theorem bill_mono (R : ℝ) {C a b c d : ℝ} (hc : 0 ≤ C) (k : ℕ)
    (hx : a ≤ c) (hb : 0 ≤ b) (hy : b ≤ d) :
    bill R C k a b ≤ bill R C k c d := by
  unfold bill; gcongr

def cost (R C : ℝ) (k : ℕ) (g : ℕ → ℝ) (i : ℕ) :=
  bill R C k (span g 2 i) (span g (4*k) i)

end Width

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] (x : State S n) {t M R : ℝ} (s : Small (t/n) S.upper)
    {i j k : ℕ}

theorem graph_risk_bill (hx : Constructed x) (hR : R^2 = n)
    (hi : i ∈ Set.Icc j (j+1)) (hk : 0 < k) (hj : k+1 ≤ j)
    (h : Fits M t (x.supply.noise n i)) :
    S.graphRisk x s i ≤ Width.cost R (S.varianceCost M) k (S.noiseSlope x.signal s) j := by
  have he := S.variance_span x s hx hi hk hj h
  have ha := hi.1
  have hb := hi.2
  have hh : S.noiseSlope x.signal s (i+1)-S.noiseSlope x.signal s i ≤
      span (S.noiseSlope x.signal s) 2 j :=
    (step_interval (S.noise_increasing x.signal s) (by omega) (by omega)).2
  rw [graphRisk,risk,unitRate,Width.cost,Width.bill,hR]
  apply add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt hh))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact he

end Sym
end Astra

module
public import Visibility.EnergyTotal
public import Visibility.SpinFeature

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {r s : X → ℝ} {a b c : ℝ} {d : X → ℕ} {m : ℕ}

def population (r s : X → ℝ) := FiniteLaw.pi fun i => twins (r i) (s i)

theorem feature_prod (hm : 0 < m) (hd : ∑ i, d i = 2*m)
    (hr : ∀ i, active (r i)) (hs : ∀ i, active (s i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a*b*overlap d r s ≤ 2*m*c)
    (Z : J → ℝ) (x : Fin 4 → J) :
    ‖avg (population r s) (fun p => shapePower Z d (fun i => feature a b (p i)) x)‖ ≤
      radius4 Z (2*a) (2*b) c x ^ m := by
  simp only [population,shapePower]
  rw [avg_pi _ (fun i e => form Z (feature a b e) x ^ d i),norm_prod]
  simp only [feature_form]
  exact (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg _)
    (fun i _ => spin_norm (hr i) (hs i) (Z (x 0)) (Real.sqrt a*Z (x 1)) (Real.sqrt b*Z (x 2))
      (Real.sqrt a*Real.sqrt b*Z (x 3)) (d i))).trans
    (product_energy hm hd hr hs ha hb hc he _ _ _ _)

def crossFactor (a b : ℝ) (r s : X → ℝ) (x : Slots I → X) :=
  (population r s).expect (fun p => pairedWeight (fun i j => edgePair a b (p i) (p j)) x)

def geomBound (a b c : ℝ) := 1/(1-2*a)/(1-2*b)/(1-c)

theorem spin_wick (hm : 0 < Fintype.card I) (hd : ∑ i, d i = 2*Fintype.card I)
    (hr : ∀ i, active (r i)) (hs : ∀ i, active (s i))
    (ha : 2*a ∈ Set.Ico (0:ℝ) 1) (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (he : a*b*overlap d r s ≤ 2*Fintype.card I*c) :
    ∑ x ∈ assignments (Slots I) d, crossFactor a b r s x ≤
      (assignments (Slots I) d).card * geomBound a b c := by
  let N := 2*Fintype.card I
  have ha' : 0 ≤ a := by linarith [ha.1]
  have hb' : 0 ≤ b := by linarith [hb.1]
  exact degree_domination (standard N) d le_rfl (population r s)
    (fun p i => feature a b (p i)) (fun p i j => edgePair a b (p i) (p j))
    (fun p i j => feature_pair ha' hb' _ _) (fun x => radius4 (node N) (2*a) (2*b) c x ^
      Fintype.card I) (feature_prod hm hd hr hs ha' hb' hc.1 he (node N))
    (four_bound (standard N) ha hb hc le_rfl)

end Quadrature
end Visibility

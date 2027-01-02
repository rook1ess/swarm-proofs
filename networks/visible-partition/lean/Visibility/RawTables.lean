module
public import Visibility.PairBias
public import Visibility.WeightedFringe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Astra.Binary ScoreTest
namespace RecoveryFit
variable {k m D l j : ℕ} [NeZero m]

def endpoints (h : Mark (Fin k)) (v : Fans k m) (D l j : ℕ) (e : Edge m) :=
  starValue h D l (v e.val.1) * starValue h D j (v e.val.2)

/-- Only observed variables enter the table. For an edge {a,b}, a<b,
use order l at a and order j at b. -/
def fromGraph (N : ℝ) (h : Mark (Fin k)) (v : Fans k m) (g : Graph m) : Tables where
  single D l := empiricalMean (starValue h D l) v
  pairs D l j := (2*N/(m:ℝ)^2) * weighted (endpoints h v D l j) g

omit [NeZero m] in
theorem endpoints_ok (h : Mark (Fin k)) (v : Fans k m) (hl : l ≤ 2*D) (hj : j ≤ 2*D)
    (e : Edge m) : endpoints h v D l j e ∈ Set.Icc (0:ℝ) 1 :=
  unit_prod (star_ok _ hl _) (star_ok _ hj _)

end RecoveryFit
namespace SBM
open RecoveryFit
variable {L : Type*} [Fintype L] (M : SBM L) {k m D l j : ℕ} [NeZero k] [NeZero m]
  {N K s b : ℝ}

theorem single_deviation (N : ℝ) (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : m ≤ k) (h : Mark (Fin k)) (x : Labels k L) (hl : l ≤ 2*D) :
    (M.freshGraph m s x).expect (fun z =>
      |(fromGraph N h (leaves z.1) z.2).single D l -
        moment M.prior.weight (M.posn D s h x) l|) ≤ (2+2*s^2*b^2)/Real.sqrt m := by
  rw [freshGraph,expect_bind]
  simp only [fromGraph,expect_const]
  let f := fun u : L × Obs (Fin k) => starValue h D l u.2
  have hf : ∀ v, |f v| ≤ 1 := fun v => unit_abs (star_ok h hl v.2)
  have he := iid_fluctuation (n := m) (M.freshLaw s x) f zero_le_one hf
  have ht := (M.fresh_moment sm hu h x hl).trans (div_root (by positivity) hm)
  rw [add_div]
  rw [mul_one] at he
  exact add_bias _ he ht

omit [NeZero k] in
theorem fringe_deviation (hK : 0 < K) (hN : N = K*m) (hr : 1/N = s/k)
    (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (v : Batch L k m) (hl : l ≤ 2*D) (hj : j ≤ 2*D) :
    (M.fringe (s/k) (fun i => (v i).1)).expect (fun g =>
      |(fromGraph N h (leaves v) g).pairs D l j -
        (2/(m:ℝ)^2)*oriented (M.interaction h D l j) v|) ≤ 2*Real.sqrt (K*b)/Real.sqrt m := by
  rw [← hr] at sm ⊢
  let w := M.weights m (fun i => (v i).1)
  have hw : ∀ e, w e ∈ Set.Ioc (0:ℝ) b := fun e => ⟨M.positive _ _,hu _ _⟩
  exact weighted_error hK hN sm hw (endpoints_ok h (leaves v) hl hj)

end SBM
end Visibility

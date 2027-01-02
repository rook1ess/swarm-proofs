module
public import Visibility.StarLipschitz

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

open MeasureTheory

theorem poisson_transfer {g : ℕ → ℝ} {x r E : ℝ} (ht : 0 ≤ t)
    (hs : HasSum (fun j => pois t j*g j) x)
    (hle : ∀ j, |g j| ≤ r^j*(exp t*b^j*E)) :
    |x| ≤ exp (t*r*b)*E := by
  apply le_of_tendsto_of_tendsto hs.abs (majorant_sum t b r E)
  apply Eventually.of_forall
  intro s
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (pois_nonneg ht _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle j) (pois_nonneg ht _)

omit [DecidableEq L] in
theorem bpSize (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b) (μ : Law L) (f : C(Msg L,ℝ)) :
    |M.bpValue t μ f| ≤ exp (t*b)*‖f‖ := by
  have h := poisson_transfer (b := b) (r := 1) (E := ‖f‖) ht (M.bpValue_sum ht μ f)
    (fun j => by simpa using M.test_bound hu ht μ f j)
  simpa using h

def siteDist (P : FiniteLaw (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :=
  moveDist (fun i => vertex i P) (fun i => vertex i Q)

theorem bpMove (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (P : FiniteLaw (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    |M.bpValue t (emp P) f-M.bpValue t (emp Q) f| ≤
      exp (t*2*b) * ((‖f‖+2*C)*siteDist P Q) := by
  have hs := (M.bpValue_sum ht (emp P) f).sub (M.bpValue_sum ht (emp Q) f)
  simp only [← mul_sub] at hs
  apply poisson_transfer ht hs
  intro j
  rw [draw_sites P j (M.test_cont t f.continuous),draw_sites Q j (M.test_cont t f.continuous)]
  have hm := coupling_draw (fun i => vertex i P) (fun i => vertex i Q) (k := j)
    (by positivity : 0 ≤ (‖f‖+2*C)*(exp t*b^j)) (M.child_move ht hb hu f hc hl)
  apply hm.trans
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (@Nat.lt_two_pow_self j).le
  have hd : 0 ≤ siteDist P Q := move_dist_pos _ _
  change j * ((‖f‖+2*C)*(exp t*b^j)*siteDist P Q) ≤ _
  exact (mul_le_mul_of_nonneg_right hj
    (by positivity : 0 ≤ (‖f‖+2*C)*(exp t*b^j)*siteDist P Q)).trans_eq (by ring)

end SBM
end Visibility

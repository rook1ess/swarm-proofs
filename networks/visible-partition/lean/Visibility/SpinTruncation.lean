module
public import Visibility.ParentMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D : ℝ}

def cutoff (D : ℝ) := 16*D^2+1

def spins (R : Hidden A) (y : Labels n A) :=
  FiniteLaw.pi fun i => ternary (R.r (y i))

def maxSpin (M : Mother A) (D : ℝ) (y : Labels n A) (x : Fin n → Spin) :=
  massRate (marked (M.weights y) x) ≤ cutoff D

theorem marked_mean (h : M.Large D n) (R : Hidden A) (y : Labels n A) :
    (spins R y).expect (fun x => massRate (marked (M.weights y) x)) ≤ 2*D^2 := by
  let f (i : Fin n) (x : Spin) := M.w (y i)*sign x
  have hf (i) (x) : |f i x| ≤ D := by
    have hs : |sign x| ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
      exact sign_small x
    unfold f
    rw [abs_mul,abs_of_pos (M.pos _)]
    exact (mul_le_of_le_one_right (M.pos _).le hs).trans (h.bound _)
  have hm : cost n (∑ i, (ternary (R.r (y i))).expect (f i)) 0 ≤ 0 := by
    simp [f,cost,expect_mul_left,sign_mean (R.valid _)]
  have hh := cost_average _ _ h.pos hf hm
  simp only [cost,sub_zero,totalValue,f,add_zero] at hh
  exact hh

theorem marked_rare (h : M.Large D n) (R : Hidden A) (y : Labels n A) :
    prob (spins R y) (fun x => ¬ M.maxSpin D y x) ≤ 1/8 := by
  have hp : 0 < cutoff D := by unfold cutoff; positivity
  rw [← mul_le_mul_iff_right₀ hp,prob,← expect_mul_left]
  apply le_trans _ ((marked_mean h R y).trans (show 2*D^2 ≤ cutoff D*(1/8) by
    unfold cutoff;linarith))
  apply expect_mono
  intro x
  by_cases hx : M.maxSpin D y x
  · simp only [hit,hx,not_true_eq_false,↓reduceIte,mul_zero]
    exact mass_nonneg _
  simpa only [hit,hx,not_false_eq_true,↓reduceIte,mul_one] using (lt_of_not_ge hx).le

def kernelLaw (M : Mother A) (R : Hidden A) (y : Labels n A) (x : Fin n → Spin) :=
  FiniteLaw.pi (fun e => coin (signalRate (M.weights y) R.a x e))

def trimmed (M : Mother A) (R : Hidden A) (D : ℝ) (g : Graph n) :=
  (M.labels n).expect fun y => (spins R y).expect fun x =>
    hit (M.maxSpin D y) x * (M.kernelLaw R y x).weight g

theorem trimmed_nonneg (M : Mother A) (R : Hidden A) (D : ℝ) (g : Graph n) :
    0 ≤ M.trimmed R D g :=
  expect_nonneg _ fun y => expect_nonneg _ fun x =>
    mul_nonneg (hit_mem _ _).1 ((M.kernelLaw R y x).nonneg g)

theorem trimmed_le (M : Mother A) (R : Hidden A) (D : ℝ) (g : Graph n) :
    M.trimmed R D g ≤ ((M.child R).law n 1).weight g := by
  rw [law_child]
  exact expect_mono _ fun y => expect_mono _ fun x =>
    mul_le_of_le_one_left ((M.kernelLaw R y x).nonneg g) (hit_mem _ _).2

theorem trimmed_total (h : M.Large D n) (R : Hidden A) :
    1-1/8 ≤ ∑ g : Graph n, M.trimmed R D g := by
  let P := M.labels n
  have he : (∑ g : Graph n, M.trimmed R D g) =
      P.expect (fun y => prob (spins R y) (M.maxSpin D y)) := by
    symm
    unfold trimmed
    rw [← expect_fintype_sum P (fun g y => (spins R y).expect fun x =>
      hit (M.maxSpin D y) x * (M.kernelLaw R y x).weight g)]
    apply expect_congr
    intro y
    rw [← expect_fintype_sum (spins R y) (fun g x =>
      hit (M.maxSpin D y) x * (M.kernelLaw R y x).weight g)]
    simp only [prob,← Finset.mul_sum,(M.kernelLaw R y _).total,mul_one]
  rw [he]
  apply le_trans (P.expect_const _).symm.le
  apply expect_mono
  intro y
  have hh := marked_rare h R y
  rw [prob_compl] at hh
  linarith

end Mother
end Visibility

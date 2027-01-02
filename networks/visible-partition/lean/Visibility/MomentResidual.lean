module
public import Visibility.FiniteAtoms

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open ScoreTest
variable {L : Type*} [Fintype L] {j : ℕ} {u ε : ℝ} {m m' : ℕ → ℝ}

def reduce (u : ℝ) (m : ℕ → ℝ) (k : ℕ) := m (k+2) - 2*u*m (k+1) + u^2*m k

/-- Integrate the squared polynomial with roots v against the input moments. -/
def residual : (j : ℕ) → (Fin j → ℝ) → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, _, m => m
  | j+1, v, m => residual j (Fin.tail v) (reduce (v 0) m)

theorem reduce_moment (v : ℝ) (p x : L → ℝ) :
    reduce v (moment p x) = moment (fun a => p a*(x a - v)^2) x := by
  funext k
  simp only [reduce,moment,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem residual_eq (v : Fin j → ℝ) (p x : L → ℝ) (k : ℕ) :
    residual j v (moment p x) k =
      ∑ a, p a * (∏ i, (x a-v i)^2) * (x a)^k := by
  induction j generalizing p with
  | zero => simp [residual,moment]
  | succ j ih =>
    rw [residual,reduce_moment,ih]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.prod_univ_succ]
    simp [Fin.tail,mul_assoc]

theorem reduce_error (hu : u ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    (ha : |m (k+2)-m' (k+2)| ≤ ε) (hb : |m (k+1)-m' (k+1)| ≤ ε)
    (hc : |m k-m' k| ≤ ε) : |reduce u m k - reduce u m' k| ≤ 4*ε := by
  have hε := (abs_nonneg _).trans hc
  have he : |2*u*(m (k+1)-m' (k+1))| ≤ 2*ε := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu.1)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hu.2) hb (abs_nonneg _) (by norm_num)
  have hd : |u^2*(m k-m' k)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)).trans hc
  unfold reduce
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he,abs_le.mp ha,abs_le.mp hd]

theorem residual_error {v : Fin j → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    (h : ∀ l ≤ k+2*j, |m l - m' l| ≤ ε) :
    |residual j v m k - residual j v m' k| ≤ 4^j * ε := by
  induction j generalizing m m' ε with
  | zero => simpa only [residual,pow_zero,one_mul] using h k (by omega)
  | succ j ih =>
    rw [residual,residual,pow_succ,mul_assoc]
    apply ih (fun i => hv i.succ)
    intro l hl
    exact reduce_error (hv 0) l (h _ (by omega)) (h _ (by omega)) (h l (by omega))

def detects (j : ℕ) (τ : ℝ) (m : ℕ → ℝ) :=
  ∀ v : Fin j → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) → τ ≤ residual j v m 0

theorem detects_transfer {τ σ : ℝ} (h : ∀ l ≤ 2*j, |m l-m' l| ≤ ε)
    (he : σ + 4^j*ε ≤ τ) (hd : detects j τ m) : detects j σ m' := by
  intro v hv
  have ha := residual_error (m := m) (m' := m') (ε := ε) hv 0 (by simpa using h)
  linarith [hd v hv,(abs_le.mp ha).2]

end Net
end Visibility

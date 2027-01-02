module
public import Visibility.ProfileMass
public import Astra.Concentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Function Real

variable {n : ℕ} {A : Type*} [Fintype A] (P : Fin n → FiniteLaw A)
    (f : Fin n → A → ℝ) {D t B : ℝ}

def cost (n : ℕ) (S t : ℝ) := (S-t)^2 / (2*n)
def totalValue (f : Fin n → A → ℝ) (x : Fin n → A) := ∑ i, f i (x i)

theorem total_mean :
    (pi P).expect (totalValue f) = ∑ i, (P i).expect (f i) := by
  unfold totalValue
  rw [expect_fintype_sum (pi P) (fun i x => f i (x i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← average_invariant P i]
  unfold average
  simp only [update_self,expect_const]

theorem total_variance (hf : ∀ i j, |f i j| ≤ D) :
    (pi P).covariance (totalValue f) (totalValue f) ≤ n*(2*D)^2 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [totalValue,FiniteLaw.covariance]
    exact mul_self_nonneg _
  have : Nonempty A := by
    by_contra! h
    have hp := (P ⟨0,Nat.pos_of_ne_zero hn⟩).total
    simp at hp
  have ho : Osc (totalValue f) (fun _ => 2*D) := by
    intro x i u v
    unfold totalValue
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [update_self,update_self]
      exact (abs_sub _ _).trans (by linarith [hf i u,hf i v])
    · intro j _ hj
      simp [update_of_ne hj]
    simp
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using variance_coarse P ho

theorem cost_average (hn : 0 < (n:ℝ)) (hf : ∀ i j, |f i j| ≤ D)
    (h : cost n (∑ i, (P i).expect (f i)) t ≤ B) :
    (pi P).expect (fun x => cost n (totalValue f x) t) ≤ 2*D^2+B := by
  have hv := total_variance P f hf
  have he : (pi P).expect (fun x => (totalValue f x - t)^2) =
      (pi P).covariance (totalValue f) (totalValue f) +
        ((pi P).expect (totalValue f)-t)^2 := by
    simp only [FiniteLaw.covariance,sub_sq,expect_add,expect_sub,expect_mul_left,expect_mul_right,
      expect_const,sq (totalValue f _)]
    ring
  rw [← total_mean P f,cost,div_le_iff₀ (by positivity)] at h
  simp only [cost,expect_div,he]
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem negative_exp {X : Type*} [Fintype X] (p : FiniteLaw X)
    {u : X → ℝ} (h : p.expect u ≤ B) : exp (-B) ≤ p.expect (fun x => exp (-u x)) := by
  have he := p.expect_mono (f := fun x => exp (-B)*(B-u x+1))
    (g := fun x => exp (-u x)) (fun x => by
      apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
      rw [← exp_add];congr 1;ring)
  rw [expect_mul_left,expect_add,expect_sub,expect_const,expect_const] at he
  exact (le_mul_of_one_le_right (exp_pos _).le (by linarith)).trans he

end Listing
end Visibility

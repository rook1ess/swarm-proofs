module
public import Visibility.ResampleLabels
public import Visibility.SparseInvisible

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Perturb
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {n D : ℕ}
    {t B ε : ℝ} {f : L → ℝ}

/-- A uniform bound for deterministic rules also applies after arbitrary
randomization that uses the same observations. -/
theorem random_rule {Y : Type*} [Fintype Y] (S : Finset (Fin n))
    (K : Labels n L → Graph n → FiniteLaw Y) (hK : reads S K)
    (X : Y → Weight (Fin n))
    (h : ∀ W : Labels n L → Score n, reads S W →
      (M.joint n t).expect (fun z => correlation f (W z.1) z) ≤ ε) :
    (M.joint n t).expect (fun z => (K z.1 z.2).expect fun a =>
      correlation f (fun _ => X a) z) ≤ ε := by
  classical
  obtain ⟨a₀⟩ := M.inhabited
  let cut := fun (x : Labels n L) i => if i ∈ S then x i else a₀
  let R := fun z : Sample n L => K z.1 z.2
  let U := fun (u : Sample n L → Y) (x : Labels n L) (g : Graph n) => X (u (cut x,g))
  have hu (u) : reads S (U u) := by
    intro x y hxy
    have he : cut x = cut y := funext fun i => by
      unfold cut; split
      · rename_i hi; exact hxy i hi
      · rfl
    unfold U
    rw [he]
  have he (z : Sample n L) : (K z.1 z.2).expect (fun a => correlation f (fun _ => X a) z) =
      (pi R).expect (fun u => correlation f (U u z.1) z) := by
    have ha : R (cut z.1,z.2) = K z.1 z.2 :=
      congrFun (hK _ _ (fun i hi => by simp [cut,hi])) _
    have hb := one R (cut z.1,z.2) (fun a => correlation f (fun _ => X a) z)
    rw [ha] at hb
    exact hb.symm
  simp only [he]
  rw [swap_expect]
  exact ((pi R).expect_mono (fun u => h _ (hu u))).trans_eq (expect_const _ _)

theorem random_cost (hn : 0 < (n:ℝ)) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B)
    (h : ∀ S : Finset (Fin n), D*S.card ≤ n → ∀ W : Labels n L → Score n, reads S W →
      (M.joint n t).expect (fun z => correlation f (W z.1) z) ≤ ε)
    (S : Finset (Fin n)) (K : Labels n L → Graph n → FiniteLaw (Graph n)) (hK : reads S K)
    (X : Score n) :
    (M.joint n t).expect (fun z => (K z.1 z.2).expect fun g =>
      correlation f X (z.1,g)) ≤ ε + (B*D/n)*S.card := by
  by_cases hS : D*S.card ≤ n
  · exact (M.random_rule S K hK X (h S hS)).trans (le_add_of_nonneg_right (by positivity))
  have hu : (n:ℝ) ≤ D*(S.card:ℝ) := by exact_mod_cast le_of_not_ge hS
  have hb : B ≤ B*D/n*S.card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hB
  apply le_trans _ (hb.trans (le_add_of_nonneg_left hε))
  apply le_trans _ ((M.joint n t).expect_const B).le
  apply expect_mono
  intro z
  exact ((K z.1 z.2).expect_mono (fun g => corr_bound hB hf X (z.1,g))).trans_eq (expect_const _ _)

end SBM
end Visibility

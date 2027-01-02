module

public import Astra.DiscreteMean

@[expose] public section
noncomputable section
namespace Astra.Sym
open Supply Chain FiniteLaw
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L]
    (S : Sym L) (n : ℕ) [NeZero n] (A : Supply L) {t : ℝ}

def analytic (t : ℝ) (j : ℕ) := S.free t (A.noise n j)
def selected (t : ℝ) (j : ℕ) := S.star t (A.noise n j)

theorem analytic_zero (t : ℝ) : S.analytic n A t 0 = S.free t A := by
  apply free_congr
  · rw [noise_mass]; simp
  intro f hf
  rw [noise_moment _ _ _ hf]; simp

theorem analytic_inc (ht : 0 ≤ t) (j : ℕ) (D : Balanced L) :
    S.coupling (S.selected n A t j).val D.val ≤
      n * (S.analytic n (A.addDir n D) t j - S.analytic n A t j) ∧
    n * (S.analytic n (A.addDir n D) t j - S.analytic n A t j) ≤
      S.coupling (S.selected n A t (j+1)).val D.val := by
  have he : S.analytic n (A.addDir n D) t j = S.free t ((A.noise n j).addDir n D) := by
    apply free_congr
    · rw [noise_mass,add_mass,add_mass,noise_mass]; ring
    intro f hf
    rw [noise_moment _ _ _ hf,add_moment _ _ _ hf,add_moment _ _ _ hf,noise_moment _ _ _ hf]
    ring
  rw [he,analytic]
  have hh := (S.push_bounds (A.noise n j) ht (unitRate_pos n).le D).2
  have h₁ := S.coupling_inc (S.dominate_dir (n := n) ht A j D) D.property
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk : n * unitRate n = (1:ℝ) := mul_div_cancel₀ _ hn.ne'
  have hl := mul_le_mul_of_nonneg_left hh.1 hn.le
  have hu := mul_le_mul_of_nonneg_left (hh.2.trans
    (mul_le_mul_of_nonneg_left h₁ (unitRate_pos n).le)) hn.le
  rw [← mul_assoc,hk,one_mul] at hl
  rw [← mul_assoc,hk,one_mul] at hu
  exact ⟨hl,hu⟩

theorem analytic_next (t : ℝ) (j : ℕ) :
    S.analytic n (A.addDir n (full L)) t j = S.analytic n A t (j+1) := by
  apply free_congr
  · rw [noise_succ_mass,noise_mass,add_mass,noise_mass]; ring
  intro f hf
  rw [noise_succ_moment _ _ _ hf,noise_moment _ _ _ hf,add_moment _ _ _ hf,noise_moment _ _ _ hf]
  ring

theorem analytic_steps (ht : 0 ≤ t) :
    BoundedSteps (fun j => n*S.analytic n A t j) S.markBound := by
  have he (j) := S.analytic_inc n A ht j (full L)
  simp only [S.analytic_next,mul_sub] at he
  exact ⟨⟨monotone_nat_of_le_succ (fun j => (he j).2.trans (he (j+1)).1),
    fun _ => rfl⟩,fun j => ⟨(S.coupling_nonneg _ _).trans (he j).1,
      (he j).2.trans (S.coupling_cap _ _)⟩⟩

end Astra.Sym

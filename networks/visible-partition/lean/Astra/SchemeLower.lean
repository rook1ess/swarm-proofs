module

public import Astra.SchemeUpper
public import Astra.PenaltyStep

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def adjusted (S : Sym L) (n m : ℕ) [NeZero n] (A : Supply L) (t : ℝ) (j : ℕ) :=
  n*S.analytic n A t j - price m S.markBound j

theorem max_analytic (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m]
    (A : Supply L) (ht : 0 ≤ t) :
    ∃ j, 2 ≤ j ∧ (∀ i, adjusted S n m A t i ≤ adjusted S n m A t j) ∧
      S.Hamiltonian (S.selected n A t j).val - S.Hamiltonian (S.selected n A t (j-1)).val ≤
        6*(S.markBound/m) := by
  obtain ⟨i,hi,he⟩ := price_max (S.analytic_steps n A ht) m
  refine ⟨i,hi,he,?_⟩
  apply (S.H_order (S.selected n A t (i-1)).property (S.selected n A t i).property
    (S.noise_mono ht A (Nat.sub_le _ _))).trans
  have hh (l : ℕ) := S.analytic_inc n A ht l (Chain.full L)
  simp only [S.analytic_next,mul_sub] at hh
  exact price_gap (u := fun l => n*S.analytic n A t l) (g := fun l => S.coupling (S.selected n A t l).val (reveal L))
    hi (fun l => (hh l).1) (fun l => (hh l).2) he

theorem advance_at (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m]
    (A : Supply L) (ht : 0 ≤ t) :
    ∃ j, (∀ i, adjusted S n m A (t+unitRate n) i ≤ adjusted S n m A (t+unitRate n) j) ∧
      adjusted S n m A (t+unitRate n) j ≤ adjusted S n m A t j +
        S.Hamiltonian (S.selected n A t j).val + 6*(S.markBound/m) := by
  have hu : t ≤ t+unitRate n := le_add_of_nonneg_right (unitRate_pos n).le
  obtain ⟨i,hi,he,hh⟩ := max_analytic S n m A (ht.trans hu)
  refine ⟨i,he,?_⟩
  have hl := S.dominate_time ht (ht.trans hu) le_rfl A (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hl
  have hv := S.H_inc hl
  have hs := (S.time_bounds (A.noise n i) ht hu).2.2
  rw [add_sub_cancel_left] at hs
  have ha := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : n*unitRate n = (1:ℝ) := mul_div_cancel₀ _ hp.ne'
  rw [← mul_assoc,hm,one_mul] at ha
  unfold adjusted Sym.analytic Sym.selected
  unfold Sym.selected at hh
  linarith only [ha,hv,hh]

theorem lower_step (hd : Covers S d ε) {v : Supply L → ℝ} {b : ℝ} (ht : 0 ≤ t)
    (hv : ∀ A : Supply L, ∀ j, adjusted S n m A t j ≤ v A+b)
    (A : Supply L) (i : ℕ) :
    adjusted S n m A (t+unitRate n) i ≤ operator S d n v A + b + (2*ε+6*(S.markBound/m)) := by
  obtain ⟨l,he,hi⟩ := advance_at S n m A ht
  apply (he i).trans
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
  apply le_operator
  intro k
  obtain ⟨r,hr⟩ := hd.lower (S.selected n A t l).property k
  refine ⟨r,?_⟩
  have ha := (S.analytic_inc n A ht l (d r)).1
  have hh := hv (A.addDir n (d r)) l
  unfold adjusted at hi hh ⊢
  linarith only [hi,ha,hh,hr]

end Astra.Scheme

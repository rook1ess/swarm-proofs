module

public import Astra.DirectionNet
public import Astra.AnalyticMean

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def average (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (A : Supply L) (t : ℝ) :=
  n*S.meanFree n m A t 0

theorem average_gap (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (A : Supply L) (ht : 0 ≤ t) :
    average S n m A t-n*S.free t A ∈ Set.Icc 0 (m*S.markBound) := by
  have he := (S.analytic_steps n A ht).smooth_gap (m := m) 0
  rw [S.analytic_zero] at he
  simp only [average,Sym.meanFree,meanSeq,expect_mul_left] at he ⊢
  exact he

theorem average_step (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (A : Supply L) (ht : 0 ≤ t) :
    S.Hamiltonian (S.meanStar n m A t 0) ≤
      average S n m A (t+unitRate n)-average S n m A t := by
  have hs := S.meanStar_order n m A ht 0
  have hh (i : ℕ) : S.Hamiltonian (S.selected n A t i).val ≤
      n*(S.analytic n A (t+unitRate n) i-S.analytic n A t i) := by
    have ht' := le_add_of_nonneg_right (a := t) (unitRate_pos n).le
    have he := (S.time_bounds (A.noise n i) ht ht').2.1
    rw [add_sub_cancel_left] at he
    have hi := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← mul_assoc,unitRate,mul_div_cancel₀ _ hp.ne',one_mul] at hi
    exact hi
  apply hs.trans
  unfold average Sym.meanFree meanSeq
  rw [← mul_sub,← expect_sub,← expect_mul_left]
  exact expect_mono _ fun _ => hh _

theorem upper_step (hd : Covers S d ε) {v : Supply L → ℝ} {b : ℝ} (ht : 0 ≤ t)
    (hv : ∀ A : Supply L, v A ≤ average S n m A t+b) (A : Supply L) :
    operator S d n v A ≤ average S n m A (t+unitRate n) + b + (2*ε+S.markBound/m) := by
  obtain ⟨i,hi⟩ := hd.upper (S.meanStar_centered n m A t 0)
  apply operator_le i
  intro l
  have he := S.meanFree_mark n m A ht 0 (d l)
  rw [mul_sub] at he
  have hh := average_step S n m A ht
  have ha := hv (A.addDir n (d l))
  unfold average at hh ha ⊢
  linarith only [he,hh,ha,hi l]

end Astra.Scheme

module

public import Astra.SchemeLower

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def clock (n k : ℕ) := k*unitRate n

theorem clock_pos (n : ℕ) [NeZero n] (k : ℕ) : 0 ≤ clock n k :=
  mul_nonneg (Nat.cast_nonneg _) (unitRate_pos n).le

theorem clock_step (n k : ℕ) : clock n (k+1) = clock n k+unitRate n := by
  rw [clock,clock,Nat.cast_succ,add_mul,one_mul]

theorem init_lower (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (A : Supply L) (j : ℕ) :
    adjusted S n m A 0 j ≤ n*S.free 0 A + (m+2:ℝ)*S.markBound := by
  have hh := S.analytic_steps n A le_rfl
  have hi := (hh.1.sandwich 0 j).2
  have hu := mul_le_mul_of_nonneg_left (hh.2 (0+j)).2 (Nat.cast_nonneg (α := ℝ) j)
  simp only [zero_add,S.analytic_zero] at hi hu
  have he : (j:ℝ)*S.markBound-price m S.markBound j ≤ (m+2:ℝ)*S.markBound := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hv : (j:ℝ)*m-((j:ℝ)-2)^2 ≤ (m+2:ℝ)*m := by
      nlinarith only [sq_nonneg ((j:ℝ)-2-m),sq_nonneg ((j:ℝ)-2),sq_nonneg (m:ℝ)]
    unfold price
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv S.markBound_pos.le]
  unfold adjusted
  linarith only [hi,hu,he]

def play (S : Sym L) (d : I → Balanced L) (n : ℕ) [NeZero n] :=
  iteration S d n (fun A => n*S.free 0 A)

theorem iterate_bounds (hd : Covers S d ε) (n m : ℕ) [NeZero n] [NeZero m] (k : ℕ) :
    (∀ A, play S d n k A ≤ average S n m A (clock n k) + k*(2*ε+S.markBound/m)) ∧
    ∀ A j, adjusted S n m A (clock n k) j ≤ play S d n k A +
      ((m+2:ℝ)*S.markBound+k*(2*ε+6*(S.markBound/m))) := by
  induction k with
  | zero =>
    simp only [clock,Nat.cast_zero,zero_mul,add_zero,play,iteration]
    exact ⟨fun A => sub_nonneg.mp (average_gap S n m A le_rfl).1,init_lower S n m⟩
  | succ k ih =>
    rw [clock_step]
    constructor
    · intro A
      apply (upper_step hd (clock_pos n k) ih.1 A).trans_eq
      rw [Nat.cast_succ]; ring
    intro A j
    apply (lower_step hd (clock_pos n k) ih.2 A j).trans_eq
    rw [Nat.cast_succ]
    change play S d n (k+1) A+_+_ = _
    ring

def allowance (B ε : ℝ) (m k : ℕ) :=
  (m+2:ℝ)*B+4*(B/m)+k*(2*ε+6*(B/m))

theorem play_bound (hd : Covers S d ε) (n m : ℕ) [NeZero n] [NeZero m] (k : ℕ) :
    |play S d n k blank - n*S.F (clock n k)| ≤ allowance S.markBound ε m k := by
  have hu := (iterate_bounds hd n m k).1 blank
  have hl := (iterate_bounds hd n m k).2 blank 0
  have he := (average_gap S n m blank (clock_pos n k)).2
  rw [adjusted,S.analytic_zero,S.free_empty (clock_pos n k)] at hl
  rw [S.free_empty (clock_pos n k)] at he
  have hp : price m S.markBound 0 = 4*(S.markBound/m) := by unfold price;rw [Nat.cast_zero];ring
  have hs := S.markBound_pos
  have hi := div_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)
  unfold allowance
  rw [abs_le]
  constructor <;> linarith only [hu,hl,he,hp,hs,hi,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hi]

end Astra.Scheme

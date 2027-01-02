module

public import Astra.SchemeIterate
public import Astra.CutSeries

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

variable {v w : Supply L → ℝ} {A : Supply L} {T b : ℝ} {k : ℕ}

omit [DecidableEq L] in
theorem op_order (h : ∀ i, v (A.addDir n (d i)) ≤ w (A.addDir n (d i))+b) :
    operator S d n v A ≤ operator S d n w A+b := by
  rw [← sub_le_iff_le_add]
  apply Finset.le_inf'
  intro i _
  rw [sub_le_iff_le_add]
  apply operator_le i
  intro j
  have he := Finset.le_sup' (fun l => w (A.addDir n (d l))+
    (S.Hamiltonian (d i).val - S.coupling (d i).val (d l).val)) (Finset.mem_univ j)
  exact le_trans (by linarith only [h j]) (add_le_add_left he b)

omit [DecidableEq L] in
theorem stable (S : Sym L) (d : I → Balanced L) (n : ℕ) [NeZero n]
    (h : ∀ A : Supply L, A.mass ≤ T → v A ≤ w A+b)
    (ha : A.mass+clock n k ≤ T) : iteration S d n v k A ≤ iteration S d n w k A+b := by
  induction k generalizing A with
  | zero =>
    simp only [clock,Nat.cast_zero,zero_mul,add_zero] at ha
    exact h A ha
  | succ k ih =>
    rw [clock_step] at ha
    apply op_order
    intro i
    apply ih
    rw [add_mass]
    linarith only [ha]

def estimate (S : Sym L) (d : I → Balanced L) (n J k : ℕ) [NeZero n] :=
  iteration S d n (fun A => n*initial S J A) k blank / (n:ℝ)

theorem estimate_close (S : Sym L) (d : I → Balanced L) (n J : ℕ) [NeZero n] [NeZero J]
    (ht : clock n k ≤ T) :
    |play S d n k blank/n-estimate S d n J k| ≤ (1+T)^2*Real.log S.upper/J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh (A : Supply L) (ha : A.mass ≤ T) := abs_sub_le_iff.mp (initial_error (J := J) S A ha)
  have ha : (blank (L := L)).mass+clock n k ≤ T := by change 0+_ ≤ T;simpa using ht
  unfold estimate play
  rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add'.mpr
    refine stable _ _ _ ?_ ha
    intro A hA
    linarith only [mul_le_mul_of_nonneg_left (hh A hA).1 hn.le]
  apply sub_le_iff_le_add'.mpr
  refine stable _ _ _ ?_ ha
  intro A hA
  linarith only [mul_le_mul_of_nonneg_left (hh A hA).2 hn.le]

end Astra.Scheme

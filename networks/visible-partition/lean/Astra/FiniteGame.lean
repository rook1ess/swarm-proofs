module

public import Astra.FiniteLeaves
public import Astra.StrictComparison

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}
open MeasureTheory
variable {M H : ℕ}

/-- Evaluation using only the finite table of coefficients and a finite sum. -/
def tableRule (u : Action L M H) : IntegralRule L :=
  fun f => (tableLaw u).expect fun a => f (tablePoint a)

def interaction (S : Sym L) (u v : Action L M H) :=
  tableRule u (fun x => tableRule v (fun y => Λ (S.link x y)))

theorem interaction_eq (S : Sym L) (u v : Action L M H) :
    interaction S u v = S.coupling (directions u).val (directions v).val := by
  change _ = S.coupling ((tableLaw u).atoms tablePoint) ((tableLaw v).atoms tablePoint)
  simp only [Sym.coupling,atoms_int,interaction,tableRule]

def extra (n : ℕ) (Q : IntegralRule L) (u : Action L M H) : IntegralRule L :=
  fun f => Q f + unitRate n * tableRule u f

theorem extra_correct (n : ℕ) [NeZero n] {A : Supply L} {Q : IntegralRule L} (h : Represents Q A)
    (u : Action L M H) : Represents (extra n Q u) (A.addDir n (directions u)) := by
  intro f hf
  rw [extra,h f hf,add_moment _ _ _ hf]
  exact congrArg (fun r => A.moment f+unitRate n*r) ((tableLaw u).atoms_int tablePoint f).symm

/-- No optimization over Borel measures occurs in this recursion. -/
def finiteGame (S : Sym L) (M H n J : ℕ) :
    ℕ → IntegralRule L → ℝ → ℝ
  | 0, Q, r => n*leaf S J Q r
  | k+1, Q, r =>
    Finset.univ.inf' Finset.univ_nonempty fun i : Action L M H =>
      Finset.univ.sup' Finset.univ_nonempty fun j : Action L M H =>
        finiteGame S M H n J k (extra n Q j) (r+unitRate n) +
          (interaction S i i/2 - interaction S i j)

theorem unroll (S : Sym L) (M H n J : ℕ) [NeZero n] {Q : IntegralRule L} {A : Supply L}
    (h : Represents Q A) (k : ℕ) :
    finiteGame S M H n J k Q A.mass =
      iteration S (directions (M := M) (H := H)) n (fun B => n*initial S J B) k A := by
  induction k generalizing Q A with
  | zero => rw [finiteGame,iteration,leaf_exact S J h]
  | succ k ih =>
    rw [finiteGame,iteration,operator]
    congr 1
    funext i
    congr 1
    funext j
    rw [interaction_eq,interaction_eq]
    exact congrArg (fun y => y+(S.coupling (directions i).val (directions i).val/2 -
      S.coupling (directions i).val (directions j).val)) (ih (extra_correct n h j))

def evaluate (S : Sym L) (M : ℕ) [NeZero M] (t : ℝ) :=
  finiteGame S M (denominator L M) (M^2) M (steps (M^2) t) (fun _ => 0) 0 / (↑(M^2:ℕ):ℝ)

theorem evaluate_eq (S : Sym L) (M : ℕ) [NeZero M] (t : ℝ) :
    evaluate S M t = approximation S M t := by
  have he : Represents (fun _ => 0) (blank (L := L)) := by
    intro f _
    simp [moment,blank]
  exact congrArg (fun y => y/(↑(M^2:ℕ):ℝ))
    (unroll S M (denominator L M) (M^2) M he (steps (M^2) t))

theorem evaluate_error (S : Sym L) (M : ℕ) [NeZero M] {T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    |S.F t-evaluate S M t| ≤ errorConst S T/M := by
  rw [evaluate_eq]
  exact approximation_error S M ht hT

end Astra.Scheme

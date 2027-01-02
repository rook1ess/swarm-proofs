module

public import Astra.RootPlan

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw Direction Signal

variable {L Y Z V : Type} [Fintype L] [Nontrivial L] [Fintype Y] [Fintype Z] [Fintype V]
  {n : ℕ} [NeZero n] (i : Fin n) (hn : 2 ≤ n)
  (S : Sym L) (D : Direction L Z)

def Direction.bulkMark (b : Bool) : Signal (Labels n L) (Fin n × Z) :=
  if b then neutral (D.mark S n).base _ else D.awayMark S i hn

theorem Direction.bulk_ignores (b : Bool) : Ignores i (D.bulkMark i hn S b).send := by
  cases b
  · exact D.away_ignores S i hn
  · intro x a; rfl

omit [Fintype L] [Nontrivial L] [NeZero n] in
theorem Signal.site_both (A : Signal L Y) (R : Signal L Z) :
    (A.both R).atSite i = (A.atSite i).both (R.atSite i) := rfl

theorem flag_step (K : Labels n L → FiniteLaw Y) (A : Signal L V)
    (p : FiniteLaw (Labels n L)) (F : FiniteLaw (Labels n L) → ℝ) :
    p.after K (fun r => r.after (A.atSite i).send (fun q => q.after (D.mark S n).send F)) =
    (coin (unitRate n)).expect (fun b =>
      p.after (parallelObs K (D.bulkMark i hn S b).send) (fun r =>
        r.after (((A.both (D.rootMark S b)).atSite i).send) F)) := by
  have ht : (neutral D.base L).atSite i = neutral D.base (Labels n L) := rfl
  rw [coin_mean ⟨(unitRate_pos n).le,unitRate_le n⟩]
  simp only [D.split_mark S i hn,after_add,after_mul,Direction.bulkMark,Direction.rootMark,
    Bool.false_eq_true,↓reduceIte,after_parallel,site_both,after_both,ht,after_neutral]
  congr 2
  exact congrArg (p.after K) (funext fun r => r.after_comm _ _ _)

variable [DecidableEq L]

structure PartitionAt (S : Sym L) (i : Fin n) (B : Signal (Labels n L) Y)
    (P : RootPlan L) where
  baseline : Labels n L → FiniteLaw Y
  pieces : P.I → Labels n L → FiniteLaw Y
  invariant : Ignores i baseline
  ignores : ∀ j, Ignores i (pieces j)
  loss : ∀ j, Replacement S (pieces j) baseline (P.count j)
  split : ∀ p : FiniteLaw (Labels n L), ∀ F : FiniteLaw (Labels n L) → ℝ,
    p.after B.send F = P.flags.expect fun j =>
      p.after (pieces j) (fun r => r.after ((P.read j).atSite i).send F)

namespace PartitionAt
variable {S i} {B : Signal (Labels n L) Y} {P : RootPlan L}

def start (i : Fin n) : PartitionAt S i (Signal.empty (Labels n L)) (RootPlan.start L) where
  baseline := (Signal.empty _).send
  pieces _ := (Signal.empty _).send
  invariant _ _ := rfl
  ignores _ _ _ := rfl
  loss _ := Replacement.refl
  split p F := by
    change _ = (uniform Unit).expect fun _ => p.after (Signal.empty _).send
      (fun r => r.after (Signal.empty _).send F)
    simp only [after_empty,expect_const]

def next (A : PartitionAt S i B P) (hn : 2 ≤ n) (D : Direction L Z) :
    PartitionAt S i (B.both (D.mark S n)) (P.next S n D) where
  baseline := parallelObs A.baseline (D.awayMark S i hn).send
  pieces j := parallelObs (A.pieces j.1) (D.bulkMark i hn S j.2).send
  invariant x a := by simp only [parallelObs,A.invariant x a,D.away_ignores S i hn x a]
  ignores j x a := by simp only [parallelObs,A.ignores j.1 x a,D.bulk_ignores i hn S j.2 x a]
  loss j := by
    rcases j with ⟨j,b⟩
    cases b
    · exact (A.loss j).extra (D.awayMark S i hn).send
    · exact (A.loss j).skip D i hn _
  split p F := by
    rw [after_both,A.split]
    refine Eq.trans ?_ (P.flags.expect_bind (fun _ => coin (unitRate n)) (fun j =>
      p.after (parallelObs (A.pieces j.1) (D.bulkMark i hn S j.2).send) (fun r =>
        r.after (((P.read j.1).both (D.rootMark S j.2)).atSite i).send F))).symm
    exact P.flags.expect_congr fun j => flag_step i hn S D (A.pieces j) (P.read j) p F

end PartitionAt
end Astra

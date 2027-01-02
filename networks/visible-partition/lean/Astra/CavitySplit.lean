module

public import Astra.MarkFlags

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal Binary
variable {L Y Z : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] [Fintype Z]
    {n : ℕ} [NeZero n] {i : Fin n} {S : Sym L} {B : Signal (Labels n L) Y}
    {P : RootPlan L} {t : ℝ} {A : Supply L}

omit [Fintype L] [Nontrivial L] [DecidableEq L] [NeZero n] in
theorem Ignores.merge {K : Labels n L → FiniteLaw Y} {H : Labels n L → FiniteLaw Z}
    (hk : Ignores i K) (hh : Ignores i H) : Ignores i (parallelObs K H) := by
  intro x a
  simp only [parallelObs,hk x a,hh x a]

theorem Replacement.prepend {K H : Labels n L → FiniteLaw Y} {m : ℕ}
    (h : Replacement S K H m) (J : Labels n L → FiniteLaw Z) :
    Replacement S (parallelObs J K) (parallelObs J H) m := by
  intro p f d hd hf
  simp only [after_parallel]
  rw [← after_sub,← after_mul]
  exact abs_expect_dom _ fun _ => h _ f d hd hf

namespace PartitionAt
variable (U : PartitionAt S i B P) (s : Small (t/n) S.upper)

def core (t : ℝ) (j : P.I) := parallelObs (S.model.bulk i t) (U.pieces j)
def standard (t : ℝ) := parallelObs (S.model.bulk i t) U.baseline

theorem core_free (t : ℝ) (j : P.I) (y) :
    FreeAt i ((S.model.iid n).posterior (U.core t j) y) :=
  (S.iid_free i).condition ((S.model.bulk_ignores i t).merge (U.ignores j)) y

theorem core_loss (t : ℝ) (j : P.I) : Replacement S (U.core t j) (U.standard t) (P.count j) :=
  (U.loss j).prepend _

theorem full (F : FiniteLaw (Labels n L) → ℝ) :
    (S.model.iid n).after (S.data B s).send F =
    P.flags.expect fun j => (S.model.iid n).after (U.core t j)
      (fun r => r.after (S.freshStar i (P.read j).send t) F) := by
  let p := S.model.iid n
  rw [Sym.data,after_both,S.graph_send,after_comm,S.model.after_split i]
  have he (q : FiniteLaw (Labels n L)) : q.after (S.model.star i t) (fun r => r.after B.send F) =
      P.flags.expect (fun j => q.after (U.pieces j)
        (fun r => r.after (S.freshStar i (P.read j).send t) F)) := by
    rw [after_comm,U.split]
    simp only [S.fresh_exact i s,after_parallel]
    rfl
  simp_rw [he]
  simp only [core,after_parallel]
  exact swap_expect _ _ _

include s in
theorem corr_cavity (hP : P.Valid S n A) (j : P.I) :
    (S.model.iid n).after (U.core t j) (Direction.noisy S n).corr ≤
      (S.amplification^P.count j)^2*Real.exp (6*t*S.upper)*
        (S.model.iid n).after (U.core t j)
          (fun r => r.after (S.freshStar i (P.read j).send t) (Direction.noisy S n).corr) := by
  rw [← after_mul]
  exact after_mono _ _ fun r => S.fresh_corr i s r (P.read j) _ (hP.bounds j)

end PartitionAt
end Astra

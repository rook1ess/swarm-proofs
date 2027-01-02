module

public import Astra.AnalyticSteps

@[expose] public section
noncomputable section
namespace Astra.Sym
open Supply FiniteLaw

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L]
  (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (A : Supply L) {t u : ℝ}

def meanStar (t : ℝ) (j : ℕ) :=
  lawMean (uniform (Fin m)) fun i => (S.selected n A t (j+i.val)).val

theorem meanStar_centered (t : ℝ) (j : ℕ) : Centered (S.meanStar n m A t j) :=
  lawMean_centered _ _ fun _ => (S.selected n A t _).property

theorem meanStar_order (ht : 0 ≤ t) (j : ℕ) :
    S.Hamiltonian (S.meanStar n m A t j) ≤
      meanSeq m (fun i => S.Hamiltonian (S.selected n A t i).val) j := by
  apply S.ordered_jensen
  intro i k
  exact (le_total (j+i.val) (j+k.val)).imp (S.noise_mono ht A) (S.noise_mono ht A)

def meanFree (t : ℝ) (j : ℕ) := meanSeq m (S.analytic n A t) j

theorem meanFree_mark (ht : 0 ≤ t) (j : ℕ) (D : Balanced L) :
    n*(S.meanFree n m (A.addDir n D) t j - S.meanFree n m A t j) ≤
      S.coupling (S.meanStar n m A t j) D.val + S.markBound/m := by
  let f := fun i => S.coupling (S.selected n A t i).val D.val
  have he : n*(S.meanFree n m (A.addDir n D) t j - S.meanFree n m A t j) ≤
      meanSeq m (fun i => f (i+1)) j := by
    unfold meanFree meanSeq
    rw [← expect_sub,← expect_mul_left]
    exact expect_mono _ fun i => (S.analytic_inc n A ht _ D).2
  rw [meanStar,S.coupling_mix]
  have hs := meanSeq_shift (m := m) (u := f) j
    (fun i => ⟨S.coupling_nonneg _ _,S.coupling_cap _ _⟩)
  exact he.trans (sub_le_iff_le_add'.mp hs)

theorem meanFree_time (hu : 0 ≤ u) (ht : u ≤ t) (hδ : t ≤ u + unitRate n) (j : ℕ) :
    (t-u)*(S.Hamiltonian (S.meanStar n m A t j) - S.markBound/m) ≤
      S.meanFree n m A t j - S.meanFree n m A u j := by
  let f (r : ℝ) := fun i => S.Hamiltonian (S.selected n A r i).val
  have hstep : meanSeq m (f t) j ≤ meanSeq m (fun i => f u (i+1)) j :=
    expect_mono _ fun i => S.H_inc (S.dominate_time hu (hu.trans ht) hδ A _)
  have he : meanSeq m (fun i => f u (i+1)) j - meanSeq m (f u) j ≤ S.markBound/m :=
    meanSeq_shift j (fun i => S.H_bounds _)
  have hh : S.Hamiltonian (S.meanStar n m A t j) - S.markBound/m ≤ meanSeq m (f u) j := by
    have hm := (S.meanStar_order n m A (hu.trans ht) j).trans hstep
    linarith
  apply (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)).trans
  unfold meanFree meanSeq
  rw [← expect_sub,← expect_mul_left]
  exact expect_mono _ fun i => (S.time_bounds (A.noise n (j+i.val)) hu ht).2.1

theorem meanFree_cont (T : ℝ) (j : ℕ) :
    ContinuousOn (fun t => S.meanFree n m A t j) (Set.Icc 0 T) := by
  unfold meanFree meanSeq expect
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul (S.free_cont _ _)

end Astra.Sym

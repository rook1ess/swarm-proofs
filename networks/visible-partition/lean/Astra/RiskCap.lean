module

public import Astra.WidthContact

@[expose] public section
noncomputable section
namespace Astra.Sym
open Astra.Comp FiniteLaw Binary Supply
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] (x : State S n) {t : ℝ} (s : Small (t/n) S.upper)

def worstVar (j : ℕ) :=
  sSup (insert 0 (Set.range fun D : Direction L Bool => S.predictionVariance x.signal s D j))
def graphRisk (j : ℕ) := S.risk x s j (S.worstVar x s j)
def riskCap := 1+Real.sqrt S.markBound+S.markBound^2

theorem variance_range (j : ℕ) (D : Direction L Bool) :
    S.predictionVariance x.signal s D j ≤ S.markBound^2 := by
  rw [prediction_identity]
  apply le_trans _ (after_const (S.model.iid n) (S.graphBatch x.signal s j).send _).le
  apply after_mono
  intro p
  let m := avgBelief (S.model.iid n) (S.graphBatch x.signal s j).send
  exact sq_le_sq' (by linarith [S.coupling_nonneg (empirical p) D.law,S.coupling_cap m D.law])
    (by linarith [S.coupling_cap (empirical p) D.law,S.coupling_nonneg m D.law])

theorem worst_le (j : ℕ) {a : ℝ} (ha : 0 ≤ a) (hd : ∀ D : Direction L Bool,
    S.predictionVariance x.signal s D j ≤ a) : S.worstVar x s j ≤ a := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨D,rfl⟩)
  · exact ha
  · exact hd D

theorem worst_lower (j : ℕ) :
    0 ≤ S.worstVar x s j ∧
      ∀ D : Direction L Bool, S.predictionVariance x.signal s D j ≤ S.worstVar x s j := by
  have hb : BddAbove (insert 0 (Set.range fun D : Direction L Bool =>
      S.predictionVariance x.signal s D j)) := by
    refine ⟨S.markBound^2,?_⟩
    rintro _ (rfl|⟨D,rfl⟩)
    · exact sq_nonneg _
    · exact S.variance_range x s j D
  exact ⟨le_csSup hb (Set.mem_insert _ _),fun D =>
    le_csSup hb (Set.mem_insert_of_mem _ ⟨D,rfl⟩)⟩

theorem graphRisk_range (j : ℕ) : S.graphRisk x s j ∈ Set.Icc (0:ℝ) S.riskCap := by
  have hd : S.noiseSlope x.signal s (j+1)-S.noiseSlope x.signal s j ≤ S.markBound :=
    (sub_le_self _ (S.noise_bounds x.signal s j).1).trans (S.noise_bounds x.signal s _).2
  exact ⟨add_nonneg (add_nonneg (unitRate_pos n).le (Real.sqrt_nonneg _))
    (S.worst_lower x s j).1,add_le_add (add_le_add (unitRate_le n) (Real.sqrt_le_sqrt hd))
      (S.worst_le x s j (sq_nonneg _) (S.variance_range x s j))⟩

omit [DecidableEq L] [Nontrivial L] in
theorem riskCap_pos : 0 < S.riskCap := by unfold riskCap; positivity

end Astra.Sym

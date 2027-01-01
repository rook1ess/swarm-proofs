module
public import Swarm.Encode

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- A replacement solver gets the objective coordinate, the list of remaining
coordinates and the rows b + c·x ≥ 0. All coordinates are nonnegative. -/
abbrev Engine (α : Type) := α → List α → List (Row α) → α → ℚ

def Exact {α : Type} [DecidableEq α] (engine : Engine α) :=
  ∀ t ks R y, t ∉ ks → ks.Nodup → Valid (support t ks) R y →
    Valid (support t ks) R (realX (engine t ks R)) ∧ realX (engine t ks R) t ≤ y t

theorem solve_exact {α : Type} [DecidableEq α] : Exact (α := α) solve :=
  fun _ => solve_spec

def plan (engine : Engine (Var ι)) (D : Data ι) (L : Finset ℚ) : Plan ι :=
  let z := engine none (keys ι L) (rows D L)
  fun e h => z (some (e,h))

theorem plan_optimal {engine : Engine (Var ι)} (he : Exact engine)
    (D : Data ι) (L : Finset ℚ) (hL : L.Nonempty) :
    Optimal (liftSet L) (reals D) (liftP (plan engine D L)) := by
  let z := engine none (keys ι L) (rows D L)
  have link : Links L (realX z) (liftP (plan engine D L)) := by
    intro e h _
    rw [liftP_eq]; rfl
  have work (p) (hp : Feasible (ι := ι) (liftSet L) p) :
      Feasible (liftSet L) (liftP (plan engine D L)) ∧
      cost (liftSet L) (reals D) (liftP (plan engine D L)) ≤ cost (liftSet L) (reals D) p := by
    let y : Var ι → ℝ := fun i => match i with
      | none => cost (liftSet L) (reals D) p
      | some (e,h) => p e h
    have hy : Links L y p := fun _ _ _ => rfl
    have hv := (encoding D hy).mpr ⟨hp,le_rfl⟩
    obtain ⟨hf,ho⟩ := he none (keys ι L) (rows D L) y (keys_no L)
      (List.nodup_dedup _) hv
    obtain ⟨h₁,h₂⟩ := (encoding D link).mp hf
    exact ⟨h₁,h₂.trans ho⟩
  obtain ⟨p,hp⟩ := optimal_exists (reals D) (show (liftSet L).Nonempty from hL.image _)
  exact ⟨(work p hp.1).1,fun q hq => (work q hq).2⟩

/-- LP generation, exact solve, deterministic average-distance merging and output. -/
def fitWith (engine : Engine (Var ι)) (D : Data ι) : Data ι :=
  if (edges ι).Nonempty then roundPlan D (plan engine (padded D) (grid D))
  else fun _ => 0

theorem fitWith_correct {engine : Engine (Var ι)} (he : Exact engine) (D : Data ι) :
    Computed (reals D) (reals (fitWith engine D)) ∧
    Guarantee (reals D) (reals (fitWith engine D)) := by
  have hL : (grid D).Nonempty := (base_ne D).mono (mesh_sub _)
  have hp := plan_optimal he (padded D) (grid D) hL
  have heq : reals (padded D) = padded (reals D) := funext fun i => (lift_pad D i).symm
  rw [heq,← lift_grid] at hp
  have h := round_verified D _ hp
  unfold fitWith
  split
  · exact h
  next hne =>
    have hz : reals (fun _ : ι × ι => 0) = reals (roundPlan D (plan engine (padded D) (grid D))) := by
      funext ⟨i,j⟩
      have hij : i = j := by
        by_contra h'
        rcases lt_or_gt_of_ne h' with hi | hi
        · exact hne ⟨(i,j),by simp [edges,hi]⟩
        · exact hne ⟨(j,i),by simp [edges,hi]⟩
      subst j
      exact (Rat.cast_zero).trans (h.2.ultra.diag i).symm
    rwa [hz]

/-- Fully executable exact reference implementation. Elimination can be exponential
or worse. Use fitWith with a polynomial-time LP engine for the paper's reduction. -/
def fit (D : Data ι) : Data ι := fitWith solve D

/-- No oracle hypothesis. Every feasible real ultrametric is a valid comparator. -/
theorem fit_800 (D : Data ι) :
    Computed (reals D) (reals (fit D)) ∧ Guarantee (reals D) (reals (fit D)) :=
  fitWith_correct solve_exact D

theorem fit_sse (D : Data ι) :
    Ultra (reals (fit D)) ∧ ∀ V : Mat ι, Ultra V →
      (∑ e ∈ edges ι, ((fit D e:ℝ) - (D e:ℝ))^2) ≤ 800 *
        ∑ e ∈ edges ι, (V e - (D e:ℝ))^2 :=
  ⟨(fit_800 D).2.ultra,(fit_800 D).2.compare⟩

#print axioms plan_optimal
#print axioms fitWith_correct
#print axioms fit_800
#print axioms fit_sse
end Fit.Rational
end

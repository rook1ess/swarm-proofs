module
public import Visibility.Ray
public import Visibility.Quotient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- Unknown number of groups. Neither normalization nor positivity is imposed
on the proposed estimates. A mismatch of dimensions fails the fit test. -/
structure Estimate where
  size : ℕ
  prop : Fin size → ℝ
  strength : Fin size → Fin size → ℝ

abbrev Procedure := ∀ n : ℕ, Graph n → Estimate

variable {L C : Type*} [Fintype L] [Fintype C]

def Fits (Q : SBM C) (t : ℝ) (y : Estimate) (n : ℕ) (ε : ℝ) :=
  ∃ (e : C ≃ Fin y.size) (r s : ℝ), 0 ≤ r ∧ 0 ≤ s ∧ Real.sqrt n * (r+s) ≤ ε ∧
    (∀ a, |y.prop (e a) - Q.prior.weight a| ≤ r) ∧
    ∀ a b, |y.strength (e a) (e b) - t * Q.kernel a b| ≤ s

def FastAt (M : SBM L) (T : Procedure) (Q : SBM C) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Vanishes (fun n => M.law n t)
    (fun n g => ¬ Fits Q t (T n g) n ε)

open scoped Classical in
private def peak (K : C → C → ℝ) : ℝ :=
  if h : Nonempty C then
    letI := h
    let z := (Finset.exists_max_image Finset.univ (fun z : C × C => K z.1 z.2)
      Finset.univ_nonempty).choose
    K z.1 z.2
  else 0

private theorem peak_spec [Nonempty C] (K : C → C → ℝ) :
    ∃ a b, peak K = K a b ∧ ∀ x y, K x y ≤ K a b := by
  unfold peak
  rw [dite_eq_left (inferInstance : Nonempty C)]
  let u := Finset.exists_max_image Finset.univ (fun z : C × C => K z.1 z.2)
    Finset.univ_nonempty
  exact ⟨u.choose.1, u.choose.2, rfl, fun x y => u.choose_spec.2 (x,y) (Finset.mem_univ _)⟩

private theorem peak_pos (Q : SBM C) : 0 < peak Q.kernel := by
  have : Nonempty C := Q.inhabited
  obtain ⟨a,b,h,_⟩ := peak_spec Q.kernel
  rw [h]
  exact Q.positive _ _

private theorem peak_error (Q : SBM C) {t : ℝ} (ht : 0 < t) {y : Estimate} {n : ℕ}
    {ε : ℝ} (hf : Fits Q t y n (ε * peak Q.kernel)) :
    Real.sqrt n * |peak y.strength / peak Q.kernel - t| ≤ ε := by
  obtain ⟨e,r,s,hr,_,hrs,_,h⟩ := hf
  have : Nonempty C := Q.inhabited
  have : Nonempty (Fin y.size) := Nonempty.map e Q.inhabited
  have hp := peak_pos Q
  have hd : |peak y.strength - t * peak Q.kernel| ≤ s := by
    obtain ⟨a,b,hq,hmax⟩ := peak_spec Q.kernel
    obtain ⟨i,j,hy,hbest⟩ := peak_spec y.strength
    rw [hq, hy, abs_le]
    constructor
    · linarith [(abs_le.mp (h a b)).1, hbest (e a) (e b)]
    · obtain ⟨a',rfl⟩ := e.surjective i
      obtain ⟨b',rfl⟩ := e.surjective j
      linarith [(abs_le.mp (h a' b')).2, mul_le_mul_of_nonneg_left (hmax a' b') ht.le]
  rw [div_sub' hp.ne', mul_comm (peak Q.kernel) t, abs_div, abs_of_pos hp, ← mul_div_assoc, div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_left hr))
    (Real.sqrt_nonneg _)).trans hrs

/-- With a fixed quotient one scalar suffices. No smoothness of the family of
visible partitions, simple eigenvalue hypothesis or measurable choice is needed. -/
theorem countable_fixed (M : SBM L) (T : Procedure) (Q : SBM C) :
    {t | 0 < t ∧ FastAt M T Q t}.Countable := by
  apply (M.countable_fast (fun n g => peak (T n g).strength / peak Q.kernel)).mono
  rintro t ⟨ht,h⟩
  refine ⟨ht,fun ε hε => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h _ (mul_pos hε (peak_pos Q))) (Eventually.of_forall fun _ => prob_nonneg _ _)
  refine Eventually.of_forall fun n => prob_mono _ ?_
  intro g he hf
  exact he.not_ge (peak_error Q ht hf)

/-- The lower bound for the rate. For *every* graph-only estimator, the positive
densities at which it achieves little-o in probability at root-n scale for
*some* quotient form a countable set. The chosen partition may depend on t.
In particular this covers the left-visible quotient at every split point too. -/
theorem rate_limit (M : SBM L) (T : Procedure) :
    {t | 0 < t ∧ ∃ (m : ℕ) (π : Grouping L (Fin m)), FastAt M T (M.quotient π) t}.Countable := by
  classical
  have h : (⋃ m : ℕ, ⋃ π : Grouping L (Fin m),
      {t | 0 < t ∧ FastAt M T (M.quotient π) t}).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun π =>
      countable_fixed M T (M.quotient π)
  apply h.mono
  rintro t ⟨ht,m,π,hf⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨π,ht,hf⟩⟩

end Visibility

module
public import Visibility.GroupsPins
public import Visibility.TailsConvex

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A finite channel that shows a Poisson number of independent marks of one
vertex, when this number is one of finitely many, and nothing otherwise. -/

namespace Marks
open Real
variable {L Z : Type*} [Fintype L] [Fintype Z] (M : SBM L) (ν : FiniteLaw Z) (w : Z → Msg L)
  (τ : ℝ) (K : Finset ℕ)

/-- The messages shown, or nothing. -/
abbrev Shown (K : Finset ℕ) (Z : Type*) := Option (Σ k : K, Fin k → Z)

/-- The strength of the marks of a vertex with a given label. -/
def strength (a : L) : ℝ := ν.expect fun z => M.field a (w z)

variable {ν} in
theorem strength_pos (hν : ∀ z, 0 < ν.weight z) (a : L) : 0 < strength M ν w a := by
  have : Nonempty Z := by
    by_contra h
    have := ν.total
    rw [not_nonempty_iff] at h
    simp at this
  exact Finset.sum_pos (fun z _ => mul_pos (hν z) (M.field_pos a (w z))) Finset.univ_nonempty

theorem strength_power (a : L) (k : ℕ) :
    ∑ z : Fin k → Z, ∏ i, ν.weight (z i)*M.field a (w (z i)) = strength M ν w a^k := by
  rw [strength,expect,Finset.sum_pow',Fintype.piFinset_univ]

theorem pois_partial {t : ℝ} (ht : 0 < t) (K : Finset ℕ) : ∑ k ∈ K, pois t k < 1 := by
  obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset K
  have hp : 0 < pois t m := by unfold pois; positivity
  have h := (pois_total t).summable.sum_le_tsum (insert m K) fun k _ => pois_nonneg ht.le k
  rw [(pois_total t).tsum_eq,Finset.sum_insert hm] at h
  linarith

/-- The chance of one outcome for strength factors `f`. -/
def chance (f : Z → ℝ) (s : ℝ) : Shown K Z → ℝ
  | none => 1-∑ k ∈ K, pois (τ*s) k
  | some o => exp (-(τ*s))*(τ^(o.1:ℕ)/(o.1:ℕ).factorial)*∏ i, ν.weight (o.2 i)*f (o.2 i)

theorem chance_total (f : Z → ℝ) (s : ℝ) (hs : ν.expect f = s) :
    ∑ o, chance ν τ K f s o = 1 := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  have h (k : K) : ∑ z : Fin k → Z, chance ν τ K f s (some ⟨k,z⟩) = pois (τ*s) k := by
    simp only [chance,← Finset.mul_sum]
    have e : ∑ z : Fin k → Z, ∏ i, ν.weight (z i)*f (z i) = s^(k:ℕ) := by
      rw [← hs,expect,Finset.sum_pow',Fintype.piFinset_univ]
    rw [e,pois,mul_pow]
    ring
  simp only [h]
  rw [Finset.sum_coe_sort K fun k => pois (τ*s) k]
  exact sub_add_cancel _ _

variable {ν τ} in
theorem chance_pos (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) {f : Z → ℝ} (hf : ∀ z, 0 < f z)
    {s : ℝ} (hs : 0 < s) (o : Shown K Z) : 0 < chance ν τ K f s o := by
  cases o with
  | none =>
    have := pois_partial (mul_pos hτ hs) K
    simp only [chance]
    linarith
  | some o =>
    have : 0 < ∏ i, ν.weight (o.2 i)*f (o.2 i) :=
      Finset.prod_pos fun i _ => mul_pos (hν _) (hf _)
    simp only [chance]
    positivity

variable {ν τ} in
/-- A Poisson number of marks with mean message law `ν`, shown if their number
lies in `K`. -/
def handful (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) : Side L (Shown K Z) where
  kernel a := ⟨chance ν τ K (fun z => M.field a (w z)) (strength M ν w a),
    fun o => (chance_pos K hν hτ (fun z => M.field_pos a (w z)) (strength_pos M w hν a) o).le,
    chance_total ν τ K _ _ rfl⟩
  base := ⟨chance ν τ K (fun _ => 1) 1,
    fun o => (chance_pos K hν hτ (fun _ => one_pos) one_pos o).le,
    chance_total ν τ K _ _ (ν.expect_const 1)⟩
  positive a o := chance_pos K hν hτ (fun z => M.field_pos a (w z)) (strength_pos M w hν a) o
  full o := chance_pos K hν hτ (fun _ => one_pos) one_pos o

/-- The finite law of messages is below `a` in the convex order. -/
def Under (a : Law L) : Prop :=
  ∀ f : Msg L → ℝ, Supported f → ν.expect (fun z => f (w z)) ≤ ∫ u, f u ∂a.toMeasure

/-- The information rate of the marks when the label is known. -/
def gain : ℝ := ν.expect fun z => M.prior.expect fun a => Λ (M.field a (w z))

end Marks
end Visibility

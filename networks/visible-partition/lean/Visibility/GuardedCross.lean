module
public import Visibility.GuardedScore

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {G : Guard n}
    {D B C c : ℝ} {R S : Hidden A}

open scoped Classical in
def restricted (M : Mother A) (G : Guard n) (m : ℕ) (d : Profile n) :=
  if G m d then M.reference n m d else 0

def expense (D B C : ℝ) := exp (signalLoss D C 0) * (charge D B C)^2

theorem expense_pos (D B C : ℝ) : 0 < expense D B C :=
  mul_pos (exp_pos _) (pow_pos (charge_pos _ _ _) _)

theorem pair_score (h : M.Large D n) (hv : M.Valid B C G) (R S : Hidden A) (g : Graph n) :
    (M.parent.law n 1).weight g *
      (M.testWeight D B C G R g * M.testWeight D B C G S g) ≤
    expense D B C * weightedCross (M.restricted G) R.a S.a
      (M.localRates R n) (M.localRates S n) g := by
  change _ ≤ expense D B C * (M.restricted G (Listing.count g) (degrees g) *
    (M.effect R g * M.effect S g))
  by_cases hg : accepted G g
  · obtain ⟨_,hc,_⟩ := hv _ _ hg
    have hh := mul_le_mul_of_nonneg_right (parent_upper h hc)
      (mul_nonneg (sq_nonneg (charge D B C)) (mul_nonneg (M.effect_nonneg R g) (M.effect_nonneg S g)))
    have hf : hit (accepted G) g = 1 := by simp [hit,hg]
    unfold accepted at hg
    rw [testWeight,testWeight,hf,restricted,ite_eq_left hg,expense]
    linarith only [hh]
  have hf : hit (accepted G) g = 0 := by simp [hit,hg]
  unfold accepted at hg
  rw [testWeight,testWeight,hf,restricted,ite_eq_right hg]
  simp

def OverlapBound (M : Mother A) (G : Guard n) (R S : Hidden A) (c : ℝ) :=
  ∀ m d, ∑ i, d i = 2*m → G m d →
    R.a*S.a*overlap d (M.localRates R n d) (M.localRates S n d) ≤ 2*m*c

theorem guarded_cross (h : M.Large D n) (hv : M.Valid B C G)
    (hr : 2*R.a ∈ Set.Ico (0:ℝ) 1) (hs : 2*S.a ∈ Set.Ico (0:ℝ) 1)
    (hc : c ∈ Set.Ico (0:ℝ) 1) (he : M.OverlapBound G R S c) :
    NoFinest.dot (M.parent.law n 1) (M.testWeight D B C G R) (M.testWeight D B C G S) ≤
      expense D B C * geomBound R.a S.a c := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun g _ => pair_score h hv R S g)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (expense_pos _ _ _).le
  apply total_wick (P := M.labels n) (w := M.weights)
    (fun _ _ => M.effective_active R _) (fun _ _ => M.effective_active S _) hr hs hc
  · intro m d
    rw [restricted]
    split
    · exact M.reference_nonneg m d
    exact le_rfl
  · intro m d
    rw [restricted]
    split
    · exact le_rfl
    exact M.reference_nonneg m d
  intro m d hd hh
  rw [restricted] at hh
  split at hh
  · rename_i hg
    exact ⟨(hv m d hg).1,he m d hd hg⟩
  exact (lt_irrefl _ hh).elim

end Mother
end Visibility

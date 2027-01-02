module
public import Visibility.TrimmedComparison
public import Visibility.CodeAverage

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D B C : ℝ}

abbrev Guard (n : ℕ) := ℕ → Profile n → Prop

def Valid (M : Mother A) (B C : ℝ) (G : Guard n) :=
  ∀ m d, G m d → 0 < m ∧ (m:ℝ) ≤ C*n ∧ M.location d ≤ B

def accepted (G : Guard n) (g : Graph n) := G (Listing.count g) (degrees g)

def testWeight (M : Mother A) (D B C : ℝ) (G : Guard n) (R : Hidden A) (g : Graph n) :=
  hit (accepted G) g * (charge D B C * M.effect R g)

theorem guarded_loss {G : Guard n} (h : M.Large D n) (hv : M.Valid B C G) (R : Hidden A)
    (E : Graph n → Prop) (g : Graph n) :
    M.trimmed R D g * hit E g ≤
      (M.parent.law n 1).weight g * (M.testWeight D B C G R g * hit E g) +
        ((M.child R).law n 1).weight g * hit (fun u => ¬ accepted G u) g := by
  by_cases hg : accepted G g
  · obtain ⟨_,hm,hd⟩ := hv _ _ hg
    have hh := mul_le_mul_of_nonneg_right (trimmed_comparison h R hm hd) (hit_mem E g).1
    rw [mul_assoc] at hh
    simpa only [testWeight,show hit (accepted G) g = 1 by simp [hit,hg],
      show hit (fun u => ¬ accepted G u) g = 0 by simp [hit,hg],one_mul,mul_zero,add_zero] using hh
  simp only [testWeight,show hit (accepted G) g = 0 by simp [hit,hg],
    show hit (fun u => ¬ accepted G u) g = 1 by simp [hit,hg],zero_mul,mul_zero,mul_one,zero_add]
  exact (mul_le_of_le_one_right (M.trimmed_nonneg R D g) (hit_mem _ _).2).trans (M.trimmed_le _ _ _)

theorem guarded_power {G : Guard n} (h : M.Large D n) (hv : M.Valid B C G) (R : Hidden A)
    (hg : prob ((M.child R).law n 1) (fun u => ¬ accepted G u) ≤ 1/8) (E : Graph n → Prop) :
    prob ((M.child R).law n 1) E ≤
      NoFinest.dot (M.parent.law n 1) (M.testWeight D B C G R) (hit E) + 1/4 := by
  let P := (M.child R).law n 1
  have h₁ : ∑ g, M.trimmed R D g * hit E g ≤
      NoFinest.dot (M.parent.law n 1) (M.testWeight D B C G R) (hit E) +
      prob P (fun u => ¬ accepted G u) := by
    unfold NoFinest.dot prob expect
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => guarded_loss h hv R E g
  have h₂ : prob P E - ∑ g, M.trimmed R D g * hit E g ≤ 1-∑ g : Graph n, M.trimmed R D g := by
    rw [prob,expect,← P.total,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro g _
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (M.trimmed_le R D g)) (hit_mem E g).2
  change prob P (fun u => ¬ accepted G u) ≤ _ at hg
  change prob P E ≤ _
  linarith only [h₁,h₂,hg,trimmed_total h R]

end Mother
end Visibility

module
public import Visibility.LinearMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D B C : ℝ}

structure Large (M : Mother A) (D : ℝ) (n : ℕ) : Prop where
  pos : 0 < (n:ℝ)
  cap : 2*D^2 ≤ n
  bound : ∀ i, M.w i ≤ D

def reference (M : Mother A) (n : ℕ) := baseMass (M.labels n) M.weights

theorem Large.bounded (h : M.Large D n) (y : Labels n A) (i : Fin n) :
    M.weights y i ∈ Set.Icc (0:ℝ) D := ⟨(M.pos _).le,h.bound _⟩

theorem reference_nonneg (M : Mother A) (m : ℕ) (d : Profile n) :
    0 ≤ M.reference n m d :=
  base_nonneg _ _ (fun _ _ => (M.pos _).le) m d

def location (M : Mother A) (d : Profile n) :=
  cost n (∑ i, (M.posterior (d i)).expect M.w) (n*M.mean)

theorem reference_lower (h : M.Large D n) (m : ℕ) {d : Profile n}
    (hd : M.location d ≤ B) :
    exp (-(2*D^2+B)) * M.prefactor m d ≤ M.reference n m d := by
  have hv := cost_average (fun i => M.posterior (d i)) (fun _ => M.w) h.pos
    (fun _ i => by rw [abs_of_pos (M.pos i)];exact h.bound i) hd
  rw [reference,M.base_factor h.pos,mul_comm]
  exact mul_le_mul_of_nonneg_left (negative_exp _ hv) (M.prefactor_pos h.pos m d).le

theorem parent_lower (h : M.Large D n) (g : Graph n) :
    exp (-2*(D^2)^2) * M.reference n (count g) (degrees g) ≤ (M.parent.law n 1).weight g := by
  rw [M.law_parent,reference,baseMass,← expect_mul_left]
  exact expect_mono _ fun y => rank_lower h.pos h.cap (h.bounded y) g

theorem parent_upper (h : M.Large D n) {g : Graph n} (hc : (count g:ℝ) ≤ C*n) :
    (M.parent.law n 1).weight g ≤
      exp (signalLoss D C 0) * M.reference n (count g) (degrees g) := by
  rw [M.law_parent,reference,baseMass,← expect_mul_left]
  apply expect_mono
  intro y
  have he := signal_upper h.pos h.cap (h.bounded y)
    (by norm_num : (0:ℝ) ∈ Set.Ico (0:ℝ) 1) hc
    (by simp [massRate,marked,sign] : massRate (marked (M.weights y) (fun _ => none)) ≤ 0)
  have h0 : signalRate (M.weights y) 0 (fun _ => none) = rankRate (M.w ∘ y) := by
    ext i; simp [signalRate,signal,weights,rankRate]
  simpa only [h0,signal,zero_mul,sub_zero,mul_one,edgesProd,Finset.prod_const_one]
    using he

def conversion (D B : ℝ) := exp (2*(D^2)^2+(2*D^2+B))

theorem parent_cost (h : M.Large D n) {g : Graph n} (hd : M.location (degrees g) ≤ B) :
    M.prefactor (count g) (degrees g) ≤ conversion D B * (M.parent.law n 1).weight g := by
  have hp := (mul_le_mul_of_nonneg_left (reference_lower h (count g) hd)
    (exp_pos (-2*(D^2)^2)).le).trans (parent_lower h g)
  unfold conversion
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  simp only [show 2*(D^2)^2+(2*D^2+B)+ -2*(D^2)^2+ -(2*D^2+B) = 0 by ring,
    exp_zero,one_mul,le_refl]

end Mother
end Visibility

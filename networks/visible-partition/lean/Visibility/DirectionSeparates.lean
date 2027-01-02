module
public import Visibility.DirectionControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A}

theorem interpolate (M : Mother A) (s : Finset A) (k : ℕ) :
    M.Measured (M.interpolant s k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact M.interpolate_empty k
  | @insert i s hi ih =>
    refine ((ih (k+1)).sub ((ih k).scale (M.w i))).congr fun R => ?_
    rw [interpolant,interpolant,interpolant,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.prod_insert hi,pow_succ];ring

theorem coordinate_measured (hw : Function.Injective M.w) (i : A) :
    M.Measured (fun R => M.normalizedR R i) := by
  classical
  let s := Finset.univ.erase i
  let a := M.raw i * ∏ j ∈ s, (M.w i - M.w j)
  have ha : a ≠ 0 := mul_ne_zero (M.raw_pos _).ne'
    (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hw.ne (Finset.mem_erase.mp hj).1.symm))
  apply Measured.cancel a ha
  refine (M.interpolate s 0).congr fun R => ?_
  rw [interpolant,Finset.sum_eq_single i]
  · dsimp only [a]
    ring
  · intro j _ hj
    have hm : j ∈ s := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hm (sub_self _),mul_zero]
  simp

theorem uniform_measured (hw : Function.Injective M.w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R S : Hidden A) (i : A),
      (M.normalizedR R i-M.normalizedR S i)^2 ≤ C*M.delta R S := by
  choose c hc he using fun i => coordinate_measured hw i
  refine ⟨(∑ i, c i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => (hc _).le) one_pos,fun R S i => ?_⟩
  apply (he i R S).trans
  apply mul_le_mul_of_nonneg_right _ (M.delta_nonneg R S)
  exact (Finset.single_le_sum (f := c) (fun _ _ => (hc _).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem amplitude_lower {D : ℝ} (hw : ∀ i, M.w i ≤ D) (R : Hidden A) :
    1 ≤ D*M.amplitude R := by
  obtain ⟨i⟩ := M.parent.inhabited
  have hD := (M.pos i).trans_le (hw i)
  have hg : M.gram R R ≤ D^2 := (M.gram_bounds R R).2.trans
    ((M.prior.expect_mono (fun i => pow_le_pow_left₀ (M.pos i).le (hw i) 2)).trans_eq
      (M.prior.expect_const _))
  have hs : sqrt (M.gram R R) ≤ D := Real.sqrt_le_iff.mpr ⟨hD.le,hg⟩
  rw [amplitude,← mul_div_assoc,mul_one,one_le_div (sqrt_pos.mpr (M.gram_pos R R))]
  exact hs

end Mother
end Visibility

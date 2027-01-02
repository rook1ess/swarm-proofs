module
public import Visibility.Thinning

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb
variable {L I : Type*} [Fintype I] [DecidableEq I] [Fintype L]

theorem one (P : I → FiniteLaw L) (i : I) (f : L → ℝ) :
    (pi P).expect (fun x => f (x i)) = (P i).expect f := by
  rw [← average_invariant P i]
  unfold average
  simp only [Function.update_self,expect_const]

variable {d : ℝ} {P Q : FiniteLaw L}

/-- A prior that dominates 1-d of the old prior can be produced
by independently replacing a label with probability d. -/
theorem remainder (hd : 0 < d) (h : ∀ a, (1-d)*P.weight a ≤ Q.weight a) :
    ∃ R : FiniteLaw L, ∀ a, (1-d)*P.weight a + d*R.weight a = Q.weight a := by
  let R : FiniteLaw L := {
    weight := fun a => (Q.weight a - (1-d)*P.weight a)/d
    nonneg := fun a => div_nonneg (sub_nonneg.mpr (h a)) hd.le
    total := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,Q.total,P.total]
      field_simp
      ring }
  refine ⟨R,fun a => ?_⟩
  unfold R
  dsimp
  field_simp
  ring

variable {R : FiniteLaw L}

def replace (c : I → Bool) (y x : I → L) : I → L := fun i => if c i then y i else x i

theorem prior_eq (hd : d ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ a, (1-d)*P.weight a + d*R.weight a = Q.weight a) :
    P.output (fun a => (coin d).output (fun c => push R (fun y => if c then y else a))) = Q := by
  classical
  apply weights_ext
  intro b
  change P.expect (fun a => (coin d).expect
    (fun c => R.expect (fun y => if (if c then y else a) = b then 1 else 0))) = Q.weight b
  simp only [coin_mean hd,↓reduceIte,Bool.false_eq_true,expect_const]
  simp [expect,Finset.sum_add_distrib,mul_add,← Finset.sum_mul,P.total,← h]
  ring

theorem replace_mean (hd : d ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ a, (1-d)*P.weight a + d*R.weight a = Q.weight a)
    (F : (I → L) → ℝ) :
    (pi (fun _ : I => Q)).expect F =
      (mask d I).expect fun c => (pi (fun _ : I => R)).expect fun y =>
      (pi (fun _ : I => P)).expect fun x => F (replace c y x) := by
  let K := fun a c => push R (fun y => if c = true then y else a)
  let J := fun a => (coin d).output (K a)
  have he : P.output J = Q := prior_eq hd h
  have hh (x : I → L) (c : I → Bool) :
      (pi (fun _ : I => R)).expect (fun y => F (replace c y x)) =
        (pi (fun i => K (x i) (c i))).expect F := by
    rw [← push_mean _ (fun y => replace c y x) F]
    unfold replace K
    rw [push_product _ (fun i a => if c i then a else x i)]
  have hx (x : I → L) : (mask d I).expect (fun c =>
      (pi (fun _ : I => R)).expect (fun y => F (replace c y x))) =
      (pi (fun i => J (x i))).expect F := by
    simp only [hh]
    exact expect_iterated _ (fun i => K (x i)) F
  have hu := expect_iterated (fun _ : I => P) (fun _ => J) F
  simp only [he,← hx] at hu
  rw [← hu,swap_expect]
  exact expect_congr _ fun c => swap_expect _ _ _

def bit (c : Bool) : ℝ := if c then 1 else 0

theorem bit_mean (hd : d ∈ Set.Icc (0:ℝ) 1) (i : I) :
    (mask d I).expect (fun c => bit (c i)) = d := by
  rw [mask,toss,one _ i bit,coin_mean hd]
  simp [bit]

end Perturb
end Visibility

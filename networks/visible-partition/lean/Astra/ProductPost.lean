module

public import Astra.Marks
public import Astra.LocalPoisson

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function

variable {L Y : Type*} [Fintype L] [Fintype Y] {n : ℕ} [NeZero n]
    (p : Fin n → FiniteLaw L)

def asPrior (x : Msg L) : FiniteLaw L := ⟨x.val,x.property.1,x.property.2⟩

omit [NeZero n] in
theorem pi_eval (i : Fin n) (g : L → ℝ) :
    (pi p).expect (fun x => g (x i)) = (p i).expect g := by
  let f (j : Fin n) (b : L) := if j = i then g b else 1
  have hh (j) : (p j).expect (f j) = if j = i then (p i).expect g else 1 := by
    by_cases h : j = i <;> simp [f,h]
  have he (x : Labels n L) : g (x i) = ∏ j, f j (x j) := by simp [f]
  rw [funext he,expect_pi_product _ f]
  simp [hh]

omit [NeZero n] in
theorem pi_site [DecidableEq L] (i : Fin n) : siteBelief (pi p) i = (p i).message := by
  apply Subtype.ext
  funext a
  change (pi p).expect (fun x => if x i = a then (1:ℝ) else 0) = (p i).weight a
  rw [pi_eval p i (fun b => if b = a then (1:ℝ) else 0)]
  simp [expect]

namespace Direction
variable [DecidableEq L] (D : Direction L Y) (S : Sym L)

theorem pi_mix (i : Fin n) (y : Y) :
    (D.mark S n).mix (pi p) (i,y) = S.link (p i).message (D.msg y) := by
  rw [D.mark_mix,pi_site]

theorem pi_mark_weight (i : Fin n) (y : Y) :
    ((pi p).output (D.mark S n).send).weight (i,y) =
      (uniform (Fin n)).weight i * D.base.weight y * S.link (p i).message (D.msg y) := by
  rw [Signal.output_eq,D.pi_mix]
  rfl

omit [NeZero n] [DecidableEq L] in
theorem replace_prior (i : Fin n) (v : Msg L) (x : Labels n L) :
    S.link (p i).message v * (pi (update p i (asPrior (S.revise (p i).message v)))).weight x =
      (pi p).weight x * S.row (x i) v := by
  let q := update p i (asPrior (S.revise (p i).message v))
  have he : (∏ j ∈ Finset.univ.erase i, (q j).weight (x j)) =
      ∏ j ∈ Finset.univ.erase i, (p j).weight (x j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [show q j = p j from
      update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  change _ * (∏ j, (q j).weight (x j)) = (∏ j, (p j).weight (x j))*_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),he,
    ← Finset.prod_erase_mul _ (fun j => (p j).weight (x j)) (Finset.mem_univ i),mul_left_comm,
    mul_assoc]
  unfold q
  rw [update_self]
  exact congrArg (_ * ·) (S.revise_weight (p i).message v (x i))

theorem mark_post (i : Fin n) (y : Y)
    (ho : ((pi p).output (D.mark S n).send).weight (i,y) ≠ 0) :
    (pi p).posterior (D.mark S n).send (i,y) =
      pi (update p i (asPrior (S.revise (p i).message (D.msg y)))) := by
  apply ext_weight
  intro x
  apply mul_left_cancel₀ ho
  rw [bayes,D.pi_mark_weight,mul_assoc,replace_prior]
  change _ * ((uniform (Fin n)).weight i * D.base.weight y * S.row (x i) (D.msg y)) = _
  ring

theorem pi_after (F : FiniteLaw (Labels n L) → ℝ) :
    (pi p).after (D.mark S n).send F = (uniform (Fin n)).expect fun i =>
      D.base.expect (fun y => S.link (p i).message (D.msg y) *
        F (pi (update p i (asPrior (S.revise (p i).message (D.msg y)))))) := by
  unfold after expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  rw [← mul_assoc,← mul_assoc,← D.pi_mark_weight]
  by_cases ho : ((pi p).output (D.mark S n).send).weight (i,y) = 0
  · rw [ho,zero_mul,zero_mul]
  rw [D.mark_post p S i y ho]

end Direction
end Astra

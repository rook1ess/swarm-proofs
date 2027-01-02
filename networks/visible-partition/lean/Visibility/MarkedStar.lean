module
public import Visibility.PosteriorSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def remaining (x : Labels (n+1) L) : Labels n L := fun i => x i.succ

def markDist (P : FiniteLaw (Labels (n+1) L)) :=
  P.output (W.atLabel 0).kernel

def markedPost (P : FiniteLaw (Labels (n+1) L)) (y : Y) :=
  P.posterior (W.atLabel 0).kernel y

def receive (t : ℝ) (F : Eval (Labels (n+1) L)) :=
  M.inspectTest (n := n) t (condition (W.atLabel 0).kernel F)

omit [DecidableEq L] [NeZero n] in
theorem marked_mass (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (y : Y) (g : Labels n L → ℝ) :
    let P := M.after t Q (neighbors z)
    M.listMass t Q z * (W.markDist P).weight y *
      (W.markedPost P y).expect (fun x => g (remaining x)) =
    ∑ a, (W.kernel a).weight y * Q.expect (fun x => g x*M.listWeight t a x z) := by
  intro P
  rw [markDist,markedPost,mul_assoc,obs_eval,M.mass_factor sm hu,← M.inspect_output,mul_assoc]
  unfold P after
  rw [obs_eval,M.extend_eval]
  simp only [M.inspect_cons,M.list_factor sm hu]
  rw [expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← expect_mul_left,← expect_mul_left,← expect_mul_left]
  apply expect_congr
  intro x
  have he : remaining (Grow.cons a x) = x := funext fun i => Grow.cons_succ _ _ i
  rw [he]
  change Visibility.Star.factor t z * (M.prior.weight a * ((M.fan t a x).weight (neighbors z) *
    ((W.kernel a).weight y * g x))) = _
  ring

omit [DecidableEq L] [NeZero n] in
theorem marked_factor (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (y : Y) :
    M.listMass t Q z * (W.markDist (M.after t Q (neighbors z))).weight y =
    ∑ a, (W.kernel a).weight y * M.listed t a Q z := by
  simpa only [expect_const,mul_one,one_mul,listed] using W.marked_mass M sm hu Q z y (fun _ => 1)

omit [DecidableEq L] in
theorem star_floor (ht : 0 ≤ t) (hd : 0 < d)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (a : L) (u : Children L k) :
    ρ*exp (-(t*b))*d^k ≤ M.star t a u := by
  have hf (v : Msg L) : d ≤ M.field a v := by
    calc
      d = ∑ i, d * v.val i := by rw [← Finset.mul_sum,v.property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw a i).1 (v.property.1 i)
  have hdg : M.degree a ≤ b := (M.prior.expect_mono (f := M.kernel a) (g := fun _ => b)
    (fun i => (hw a i).2)).trans_eq (M.prior.expect_const _)
  have he : exp (-(t*b)) ≤ exp (-t*(M.degree a-1)) :=
    exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hdg ht])
  have hp : d^k ≤ ∏ j, M.field a (u j) := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hd.le) (fun j _ => hf (u j))
  rw [SBM.star,mul_assoc ρ,mul_assoc (M.prior.weight a)]
  exact mul_le_mul (hρ _) (mul_le_mul he hp (by positivity) (exp_pos _).le)
    (by positivity) (M.prior.nonneg _)

end Side
end Visibility

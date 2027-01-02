module

public import Astra.EdgeSplit

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : FiniteLaw X) (K : X → FiniteLaw Y) (R : X → FiniteLaw Z)

def parallelObs (x : X) := (K x).bind (fun _ => R x)

theorem parallel_output (y : Y) (z : Z) :
    (p.output (parallelObs K R)).weight (y,z) =
      (p.output K).weight y * ((p.posterior K y).output R).weight z := by
  change p.expect (fun x => (K x).weight y*(R x).weight z) =
    _*(p.posterior K y).expect (fun x => (R x).weight z)
  exact (p.weighted_bayes K y _).symm

theorem after_parallel (F : FiniteLaw X → ℝ) :
    p.after (parallelObs K R) F = p.after K (fun r => r.after R F) := by
  unfold after expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc,← parallel_output]
  by_cases h : (p.output (parallelObs K R)).weight (y,z) = 0
  · rw [h,zero_mul,zero_mul]
  have he : p.posterior (parallelObs K R) (y,z) = (p.posterior K y).posterior R z := by
    apply ext_weight; intro x
    apply mul_left_cancel₀ h
    rw [bayes,parallel_output,bayes_twice]
    exact (mul_assoc _ _ _).symm
  simp only [he]

theorem after_reindex (F : FiniteLaw X → ℝ) (e : Y ≃ Z)
    (h : ∀ x y, (K x).weight y = (R x).weight (e y)) :
    p.after K F = p.after R F := by
  have ho (y) : (p.output K).weight y = (p.output R).weight (e y) :=
    p.expect_congr fun x => h x y
  have he (y) : p.posterior K y = p.posterior R (e y) :=
    ext_weight fun x => by simp only [posterior,h,ho]
  apply Fintype.sum_equiv e
  intro y
  simp only [ho,he]

theorem after_irrelevant (q : FiniteLaw Z) (F : FiniteLaw X → ℝ) :
    p.after (parallelObs (fun _ => q) K) F = p.after K F := by
  rw [show parallelObs (fun _ => q) K = tagged q (fun _ => K) by rfl,tagged_after,expect_const]

end Astra.FiniteLaw

namespace Astra
open FiniteLaw Function
variable {L Y : Type} [Fintype L] [Nonempty L] [Fintype Y] {n : ℕ}
    {i : Fin n} {p : FiniteLaw (Labels n L)} {K : Labels n L → FiniteLaw Y}

def Ignores (i : Fin n) (K : Labels n L → FiniteLaw Y) :=
  ∀ (x : Labels n L) a, K (update x i a) = K x

theorem FreeAt.condition (h : FreeAt i p) (hk : Ignores i K) (y : Y) :
    FreeAt i (p.posterior K y) := by
  by_cases hy : (p.output K).weight y = 0
  · have he : p.posterior K y = p := ext_weight fun x => by simp [posterior,hy]
    rwa [he]
  intro f
  apply mul_left_cancel₀ hy
  rw [weighted_bayes,weighted_bayes,h (fun x => (K x).weight y*f x)]
  unfold Ignores at hk
  exact expect_congr _ fun x => by simp only [hk,expect_mul_left]

theorem Sym.iid_free [Nontrivial L] [DecidableEq L] (S : Sym L) (i : Fin n) : FreeAt i (S.model.iid n) :=
  fun f => (average_invariant (fun _ : Fin n => uniform L) i f).symm

end Astra

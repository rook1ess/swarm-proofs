module
public import Visibility.ConditionalMoment
public import Visibility.MixtureEntropy
public import Visibility.ShiftTheorem

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {n : ℕ} {t : ℝ}

theorem channel_interior (M : SBM L) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ (x : Labels n L) e, M.rate t x e ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨b,_,hu⟩ := M.bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t*b)),
    eventually_gt_atTop 0] with n hn hn' x e
  have ht' := M.positive (x e.val.1) (x e.val.2)
  rw [Model.rate]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (hu _ _) ht.le).trans_lt hn)⟩

theorem conditional_kl (he : M.Equitable π) (ht : 0 < t) (h : M.WeakResidual π t)
    (hn : 0 < (n:ℝ)) (hu : ∀ i j, 2*t*(M.quotient π).kernel i j ≤ n)
    (hp : ∀ (c : Labels n C) e, (M.quotient π).rate t c e ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ (x : Labels n L) e, M.rate t x e ∈ Set.Ioo (0:ℝ) 1)
    (c : Labels n C) :
    KL (M.conditionalGraph π t c) ((M.quotient π).channel t c) ≤ 1/8 :=
  kl_bernoulli_mixture (M.disintegrated π c) (q := M.refinedRates π t c)
    (hp c) (fun x => hq (projectLabels π c x)) (M.conditional_second π he ht h c hn hu (hp c))

/-- An explicit uniform KL bound, even for an arbitrary equitable partition.
The numerical condition is sufficient; the general result does not need it. -/
theorem weak_kl (he : M.Equitable π) (ht : 0 < t) (h : M.WeakResidual π t) :
    BoundedKL (observe M t) (observe (M.quotient π) t) := by
  let Q := M.quotient π
  obtain ⟨b,_,hb⟩ := Q.bound
  refine ⟨1/8,by norm_num,?_⟩
  filter_upwards [M.graph_full ht,Q.graph_full ht,Q.channel_interior ht,
    M.channel_interior ht,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*t*b))] with n hM hQ hp hq hn hu
  refine ⟨hM,hQ,?_⟩
  have hm : ∀ i j, 2*t*Q.kernel i j ≤ n :=
    fun i j => (mul_le_mul_of_nonneg_left (hb i j) (by positivity)).trans hu
  have hf (c : Labels n C) (g : Graph n) : 0 < (M.conditionalGraph π t c).weight g :=
    expect_pos _ fun x => NoiseFloor.product_pos (hq (projectLabels π c x)) g
  have hg (c : Labels n C) (g : Graph n) : 0 < (Q.channel t c).weight g :=
    NoiseFloor.product_pos (hp c) g
  change KL (M.law n t) (Q.law n t) ≤ _
  rw [← M.conditional_law π n t]
  exact kl_common (Q.iid n) hf hg (M.conditional_kl π he ht h (by positivity) hm hp hq)

end SBM
end Visibility

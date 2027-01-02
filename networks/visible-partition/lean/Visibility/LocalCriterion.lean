module
public import Visibility.FeaturePair

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace LocalMoment
open Real Huber Truncation
variable {L I C : Type*} [Fintype L] [Fintype I] [Fintype C]
   {P : FiniteLaw L} {f : I → L → ℝ} {M : SBM L} {N : SBM C}
   {n : ℕ} {t d A B δ ε : ℝ}

def cross (M : SBM L) (N : SBM C) (t : ℝ) (x y : Labels n L) :=
  (N.law n t).expect fun g =>
    ((M.channel t x).weight g / (N.law n t).weight g) *
    ((M.channel t y).weight g / (N.law n t).weight g)

theorem local_bound (M : SBM L) (N : SBM C) {ρ : ℝ} (hn : 0 < (n:ℝ)) (hδ : δ ≤ ρ)
    (hc : ∀ x y : Labels n L, good f δ n x y →
      cross M N t x y ≤ exp (B+normSq (block f x y)/(2*(A*n)))) :
    partialMoment (M.iid n) (M.channel t) (N.law n t)
      (SBM.excess (fun i : I × I => f i.1) (fun i => f i.2) δ n) ≤
      exp B * twice (M.iid n) (fun x y =>
        exp (cost (ρ*n) (block f x y)/(2*(A*n)))) := by
  unfold partialMoment twice
  rw [← expect_mul_left]
  apply expect_mono
  intro x
  rw [← expect_mul_left]
  apply expect_mono
  intro y
  change (1-hit _ y) * cross M N t x y ≤ _
  have heq := excess_iff (f := f) (δ := δ) hn x y
  dsimp only
  unfold hit
  by_cases he : good f δ n x y
  · have hp (i) := (he i).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n))
    rw [ite_eq_right (mt heq.mp (not_not.mpr he)),sub_zero,one_mul,cost_eq hp,← exp_add]
    exact hc x y he
  rw [ite_eq_left (heq.mpr he),sub_self,zero_mul]
  positivity

/-- The quadratic bound need only give a summable estimate locally. Its
exponential growth outside the truncation region may be arbitrarily large. -/
theorem compare (M : SBM L) (N : SBM C) (ht : 0 < t) (hA : 1 < A)
    (hf : Features M.prior (fun x i => f i x))
    (hz : ∀ i, energy (f i) (M.rightLaw t).val = 0)
    (hc : ∃ B ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Labels n L, good f ε n x y →
      cross M N t x y ≤ exp (B+normSq (block f x y)/(2*(A*n)))) :
    BoundedKL (observe M t) (observe N t) := by
  obtain ⟨B,ε,he',hb⟩ := hc
  obtain ⟨δ,C,hδ,hC,he⟩ := paired_exponential hf hA
  apply M.local_second_kl N ht (fun i : I × I => f i.1) (fun i => f i.2)
    (fun i => hz i.1) (lt_min hδ he') (show 0 ≤ exp B*C by positivity)
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  exact (local_bound M N hp (min_le_left δ ε) (fun x y hxy => hn x y
    (fun i => (hxy i).trans (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le)))).trans
    (mul_le_mul_of_nonneg_left (he n hp) (exp_pos B).le)

end LocalMoment
end Visibility

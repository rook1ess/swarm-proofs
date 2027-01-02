module
public import Visibility.EntryControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

variable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)


def sumEnergy (p : Children L k) := ∑ i, ∑ a, energy M p i a

theorem sumEnergy_nonneg (p : Children L k) : 0 ≤ sumEnergy M p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => energy_nonneg M _ _ _

theorem sumEnergy_cont : Continuous (sumEnergy M (k := k)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => energy_cont M i a

theorem minor_square (p : Children L k) (i a : L × L) :
    (minor M p i a)^2 ≤ sumEnergy M p * (total M p)^3 := by
  apply (div_le_iff₀ (pow_pos (total_pos M p) _)).mp
  exact (Finset.single_le_sum (f := energy M p i) (fun _ _ => energy_nonneg M _ _ _)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun j => ∑ l, energy M p j l)
    (fun _ _ => Finset.sum_nonneg fun _ _ => energy_nonneg M _ _ _) (Finset.mem_univ i))

theorem mix_square {x : L → ℝ} {C : ℝ} (u : Msg L) (h : ∀ i, (x i)^2 ≤ C) :
    (mix x u)^2 ≤ C := by
  have he (i : L) : 2*mix x u*x i - (mix x u)^2 ≤ C := by
    linarith only [sq_nonneg (x i-mix x u),h i]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (u.property.1 i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,u.property.2,one_mul,
    mul_left_comm (u.val _) (2*mix x u),← Finset.mul_sum] at hh
  change 2*mix x u * mix x u - _ ≤ _ at hh
  linarith only [hh]

theorem mix_combination (f g : L → ℝ) (u : Msg L) (a b : ℝ) :
    mix f u * a - mix g u * b = mix (fun i => f i*a - g i*b) u := by
  simp only [mix,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc]

theorem column_mix (p : Children L k) (u v : Msg L) :
    mix (fun i => value M p u (vertex i)) v = value M p u v := by
  have he : row M (flip p) u = fun i => value M p u (vertex i) :=
    funext fun i => value_flip M p (vertex i) u
  rw [← he,mix_row,value_flip]

end Walk
end Visibility

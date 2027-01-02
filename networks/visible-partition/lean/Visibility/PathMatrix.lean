module
public import Visibility.SplitPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


def entry (p : Children L k) (i a : L) := value M p (vertex i) (vertex a)
def total (p : Children L k) := ∑ i, ∑ a, entry M p i a

def minor (p : Children L k) (i a : L × L) :=
  entry M p i.1 a.1 * entry M p i.2 a.2 - entry M p i.1 a.2 * entry M p i.2 a.1

def energy (p : Children L k) (i a : L × L) :=
  (minor M p i a)^2 / (total M p)^3

theorem entry_pos (p : Children L k) (i a : L) : 0 < entry M p i a :=
  value_pos M _ _ _

theorem total_pos (p : Children L k) : 0 < total M p := by
  obtain ⟨i,_⟩ := SBM.some_pos M.centre
  have hn : (Finset.univ : Finset L).Nonempty := ⟨i,Finset.mem_univ _⟩
  exact Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => entry_pos M _ _ _) hn) hn

theorem total_cont : Continuous (total M (k := k)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    value_path M (vertex i) (vertex a)

theorem minor_cont (i a : L × L) :
    Continuous (fun p : Children L k => minor M p i a) :=
  ((value_path M _ _).mul (value_path M _ _)).sub ((value_path M _ _).mul (value_path M _ _))

theorem energy_cont (i a : L × L) :
    Continuous (fun p : Children L k => energy M p i a) :=
  ((minor_cont M i a).pow _).div ((total_cont M).pow _) fun p => (pow_pos (total_pos M p) 3).ne'

theorem energy_nonneg (p : Children L k) (i a : L × L) : 0 ≤ energy M p i a :=
  div_nonneg (sq_nonneg _) (pow_pos (total_pos M p) _).le

theorem total_join (p : Children L k) (z : Msg L) (q : Children L j) :
    total M (join p z q) ≤ total M p * total M q := by
  rw [total,total,total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [entry,value_join]
  calc
    _ ≤ ∑ a, z.val a * (∑ b, entry M p i b) * (∑ b, entry M q l b) := by
      apply Finset.sum_le_sum
      intro a _
      have h (n : ℕ) (w : Children L n) (i : L) : entry M w i a ≤ ∑ b, entry M w i b :=
        Finset.single_le_sum (f := entry M w i) (fun _ _ => (entry_pos M _ _ _).le)
          (Finset.mem_univ a)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ p i) (z.property.1 _)) (h _ q l)
        (entry_pos M q l a).le
        (mul_nonneg (z.property.1 _) ((entry_pos M p i a).le.trans (h _ p i)))
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,z.property.2,one_mul]

end Walk
end Visibility

module
public import Visibility.RiskControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

open Ordered MarkFlow
variable {p : Children L k} {r : Msg L} {i a : L × L}


def column (p : Children L k) (i : L) (v : Msg L) := value M p v (vertex i)

theorem column_positive (p : Children L k) (i : L) (v : Msg L) : 0 < column M p i v :=
  value_pos M _ _ _

theorem column_form (p : Children L k) (i : L) : Form (column M p i) :=
  ⟨row M p (vertex i),fun v => (mix_row M p (vertex i) v).symm.trans (mix_eq _ _)⟩

theorem entry_le (p : Children L k) (a i : L) : entry M p a i ≤ total M p := by
  exact (Finset.single_le_sum (f := entry M p a) (fun _ _ => (entry_pos M p _ _).le)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun a => ∑ j, entry M p a j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => (entry_pos M p _ _).le) (Finset.mem_univ a))

theorem column_le (p : Children L k) (i : L) (v : Msg L) :
    column M p i v ≤ total M p := by
  rw [column,← mix_row]
  apply (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (entry_le M p a i) (v.property.1 a)).trans_eq
  rw [← Finset.sum_mul,v.property.2,one_mul]

def test (p : Children L k) (i : L × L) :=
  quadratic (column_form M p i.1) (column_form M p i.2) (column_positive M p i.2)

theorem supported (p : Children L k) (i : L × L) : Supported (test M p i) :=
  (square_expansion (column_form M p i.1) (column_form M p i.2)
    (column_positive M p i.2)).support (square_rem_pos _ (column_positive M p i.2))

theorem test_step (p : Children L k) (i : L × L) (z v : Msg L) :
    test M (prepend z p) i v = M.link z v * test M p i (attach M z v) := by
  simp only [test,quadratic,ContinuousMap.coe_mk,column,value_prepend]
  have hp := M.link_pos z v
  field_simp

theorem test_cont (i : L × L) : Continuous (fun p : Children L k => test M p i) := by
  have hc (i : L) : Continuous (fun x : Children L k × Msg L => column M x.1 i x.2) :=
    value_cont M continuous_fst continuous_snd continuous_const
  have hh : Continuous (fun x : Children L k × Msg L =>
      (column M x.1 i.1 x.2)^2 / column M x.1 i.2 x.2) :=
    ((hc _).pow 2).div (hc _) fun x => (column_positive M _ _ _).ne'
  exact (⟨_,hh⟩ : C(Children L k × Msg L,ℝ)).curry.continuous

end Walk
end Visibility

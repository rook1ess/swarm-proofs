module
public import Visibility.MarkedChild

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


def Interior (u : Msg L) := ∀ i, 0 < u.val i

def Rich (M : SBM L) : Prop :=
  ∃ a b i j, M.kernel a i*M.kernel b j ≠ M.kernel a j*M.kernel b i

theorem noise_read (c : L → ℝ) (u : Msg L) (i : L) :
    noisy.weight i u * linearTest c (noisy.posterior i u) =
      MarkFlow.scale L*(linearTest c u+c i*u.val i) := by
  rw [linearTest,Finset.mul_sum]
  have he (j : L) : noisy.weight i u*(c j*(noisy.posterior i u).val j) =
      MarkFlow.scale L*(c j*u.val j + if j=i then c j*u.val j else 0) := by
    rw [mul_left_comm,Side.bayes]
    change c j*((MarkFlow.scale L*(1+if j=i then 1 else 0))*u.val j) = _
    split <;> ring
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,linearTest]

theorem spans (hu : Interior u) (a b : L → ℝ)
    (he : ∀ i, linearTest a (noisy.posterior i u) = linearTest b (noisy.posterior i u)) :
    a = b := by
  have hv : linearTest a u = linearTest b u := by
    rw [← (noisy (L := L)).test_linear a,← (noisy (L := L)).test_linear b]
    exact Finset.sum_congr rfl fun i _ => congrArg (noisy.weight i u * ·) (he i)
  funext i
  have hh := noise_read a u i
  rw [he,hv,noise_read] at hh
  exact (mul_right_cancel₀ (hu i).ne' (add_left_cancel
    (mul_left_cancel₀ (scale_pos L).ne' hh))).symm

theorem spans_multiple (hu : Interior u) (a b : L → ℝ) (r : ℝ)
    (he : ∀ i, linearTest a (noisy.posterior i u) =
      r*linearTest b (noisy.posterior i u)) :
    ∀ i, a i = r*b i := by
  have hh := spans hu a (fun i => r*b i+0)
    (fun i => by rw [he,linear_combo,add_zero])
  exact fun i => (congrFun hh i).trans (add_zero _)

theorem noise_rank (h : Rich M) (hu : Interior u)
    (he : ∀ x, ∃ r, ∀ a, M.field a (noisy.posterior x u) = r*M.field a u) :
    False := by
  obtain ⟨a,b,i,j,hne⟩ := h
  let c := M.field a u/M.field b u
  have hv := (M.field_pos b u).ne'
  have hh (x) : M.field a (noisy.posterior x u) = c*M.field b (noisy.posterior x u) := by
    obtain ⟨r,hr⟩ := he x
    rw [hr,hr,mul_left_comm,show c*M.field b u = _ from div_mul_cancel₀ _ hv]
  have ha := spans_multiple hu (M.kernel a) (M.kernel b) c hh
  apply hne
  rw [ha,ha]
  ring

end Ordered
end Visibility

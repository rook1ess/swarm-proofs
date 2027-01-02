module
public import Visibility.Transverse

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

variable {w : L → ℝ} (hw : ∀ i, 0 < w i)


def dot (w x y : L → ℝ) := ∑ i, w i*x i*y i

def vec (u : Msg L) (i : L) := M.field i u

def gram (hw : ∀ i, 0 < w i) : SBM L where
  prior := M.prior
  full := M.full
  kernel a j := ∑ i, w i*M.kernel i a*M.kernel i j
  positive a j := by
    have : Nonempty L := M.inhabited
    exact Finset.sum_pos (fun i _ => mul_pos (mul_pos (hw _) (M.positive i a))
      (M.positive i j)) Finset.univ_nonempty
  symmetric a j := Finset.sum_congr rfl fun i _ => by ring

theorem gram_field (a : L) (v : Msg L) :
    (gram M hw).field a v = ∑ i, w i*M.kernel i a*M.field i v := by
  simp only [gram,SBM.field,linearTest,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem gram_link (u v : Msg L) :
    (gram M hw).link u v = dot w (vec M u) (vec M v) := by
  simp only [SBM.link,gram_field,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold vec
  rw [show M.field a u = linearTest (M.kernel a) u from rfl,linearTest,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_comm (w x y : L → ℝ) : dot w x y = dot w y x :=
  Finset.sum_congr rfl fun i _ => by ring

theorem dot_form (w h : L → ℝ) : Form (fun u => dot w h (vec M u)) :=
  Form.total (A := fun i u => w i*h i*M.field i u)
    (fun i => (Form.field M i).multiply (w i*h i))

theorem field_min (h : ∀ a i, d ≤ M.kernel a i) (a : L) (v : Msg L) :
    d ≤ M.field a v := by
  apply le_trans (b := ∑ i, d*v.val i)
  · rw [← Finset.mul_sum,v.property.2,mul_one]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h a i) (v.property.1 i)

theorem mass_min (h : ∀ a i, d ≤ M.kernel a i) (u : Msg L) : d ≤ mass M u :=
  (field_min M h (Classical.choice M.inhabited) u).trans
    (Finset.single_le_sum (f := fun i => M.field i u)
      (fun _ _ => (M.field_pos _ _).le) (Finset.mem_univ _))

theorem gram_ratio (hd : 0 < d) (h : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (u z v : Msg L) : (gram M hw).link u v/(gram M hw).link z v ≤ b/d := by
  rw [div_le_iff₀ ((gram M hw).link_pos _ _),gram_link,gram_link,dot,dot,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : M.field i u ≤ b/d*M.field i z := by
    have h' := M.field_upper (fun a i => (h a i).2) i u
    have hb := (M.field_pos i u).le.trans h'
    apply h'.trans
    exact (div_mul_cancel₀ b hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left
      (field_min M (fun a i => (h a i).1) i z) (div_nonneg hb hd.le))
  unfold vec
  rw [← mul_assoc (b/d),mul_left_comm (b/d) (w i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (hw i).le)
    (M.field_pos _ _).le

end Ordered
end Visibility

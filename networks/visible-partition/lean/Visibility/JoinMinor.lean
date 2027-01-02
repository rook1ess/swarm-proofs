module
public import Visibility.PathMatrix

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


theorem minor_algebra (z x y u v : L → ℝ) :
    2 * ((∑ a, z a*x a*u a)*(∑ a, z a*y a*v a) -
      (∑ a, z a*x a*v a)*(∑ a, z a*y a*u a)) =
    ∑ a : L × L, z a.1*z a.2 * ((x a.1*y a.2-x a.2*y a.1)*(u a.1*v a.2-u a.2*v a.1)) := by
  let F (a b : L) := (z a*x a*u a)*(z b*y b*v b) - (z a*x a*v a)*(z b*y b*u b)
  have hf : (∑ a, z a*x a*u a)*(∑ a, z a*y a*v a) -
      (∑ a, z a*x a*v a)*(∑ a, z a*y a*u a) = ∑ a, ∑ b, F a b := by
    simp only [F,Finset.sum_sub_distrib,Finset.sum_mul_sum]
  rw [hf,two_mul,Fintype.sum_prod_type]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  unfold F
  ring

def middle (z : Msg L) (a : L × L) := z.val a.1 * z.val a.2

theorem minor_join (p : Children L k) (z : Msg L) (q : Children L j) (i l : L × L) :
    2 * minor M (join p z q) i l =
      ∑ a, middle z a * (minor M p i a * minor M q l a) := by
  have he (i l : L) :
      entry M (join p z q) i l = ∑ a, z.val a * entry M p i a * entry M q l a :=
    value_join M p z q (vertex i) (vertex l)
  rw [minor,he,he,he,he]
  exact minor_algebra z.val (entry M p i.1) (entry M p i.2)
    (entry M q l.1) (entry M q l.2)

def covariance (p : Children L k) (i a b : L × L) :=
  minor M p i a * minor M p i b / (total M p)^3

theorem covariance_cont (i a b : L × L) :
    Continuous (fun p : Children L k => covariance M p i a b) :=
  ((minor_cont M i a).mul (minor_cont M i b)).div ((total_cont M).pow _)
    fun p => (pow_pos (total_pos M p) 3).ne'

theorem covariance_self (p : Children L k) (i a : L × L) :
    covariance M p i a a = energy M p i a := by rw [covariance,energy,sq]

end Walk
end Visibility

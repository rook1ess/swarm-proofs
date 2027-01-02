module
public import Visibility.InverseTail
public import Visibility.Posterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

def crossOverlap {L : Type*} {n : ℕ} (f h : L → ℝ) (x y : Labels n L) :=
  |(∑ i, f (x i) * h (y i))/n|

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) (f h : L → ℝ)
    {n : ℕ} {s : ℕ → ℝ} {t ε B : ℝ}

def replicated (n : ℕ) (t : ℝ) (E : Labels n L → Labels n L → Prop) :=
  replicas (M.iid n) (M.channel t) fun x => hit (E x)

theorem replicated_opt (hB : 0 < B) (hh : ∀ a, |h a| ≤ B) :
    M.replicated n t (fun x y => ε < crossOverlap f h x y) ≤ M.opt t f (ε/B) n := by
  have : Nonempty L := M.inhabited
  let P := M.post (n := n) t
  let u := fun g y => (P g).expect (fun x => hit (fun z => ε < crossOverlap f h x z) y)
  choose y hy using fun g => (P g).expect_le_max (u g)
  let X : Score n := fun g i => ⟨h (y g i)/B,abs_le.mp (by
    rw [abs_div,abs_of_pos hB,div_le_one hB]; exact hh _)⟩
  apply le_trans _ (M.wins_le t f _ X)
  rw [wins,prob,Model.joint,expect_bind,← disintegrate (M.iid n) (M.channel t)
    (fun x g => hit (fun z => ε/B < correlation f X z) (x,g))]
  apply expect_mono
  intro g
  rw [twice,swap_expect]
  apply (hy g).trans_eq
  apply expect_congr
  intro x
  have he : B * (signedSum f X (x,g)/n) = (∑ i, f (x i)*h (y g i))/n := by
    rw [← mul_div_assoc,signedSum,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change B * (h (y g i)/B * f (x i)) = _
      field_simp
  simp only [hit,crossOverlap,correlation,← he,abs_mul,abs_of_pos hB,div_lt_iff₀' hB]

theorem replica_tail (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hz : energy f (M.rightLaw t).val = 0) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      n*M.replicated n (s n) (fun x y => ε < crossOverlap f h x y) ≤ C := by
  obtain ⟨B,hB,hh⟩ := bounded h
  obtain ⟨C,hC,hv⟩ := M.invisible_tail f ht hs hz (div_pos he hB)
  refine ⟨C,hC,?_⟩
  filter_upwards [hv] with n hn
  exact (mul_le_mul_of_nonneg_left (M.replicated_opt f h hB hh)
    (Nat.cast_nonneg n)).trans (hn (M.best (s n) f (ε/B) n))

end SBM
end Visibility

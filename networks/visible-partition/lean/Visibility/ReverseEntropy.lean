module
public import Visibility.ReverseSlope
public import Visibility.SegmentCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Astra.Binary Dissipation
namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] (M : SBM L) (N : SBM U)
  {n : ℕ} {t s u d b : ℝ}

/-- For arbitrary positive symmetric models, a one-sided KL bound at a
single higher density implies two-sided KL bounds at a lower density.
No change of either kernel is needed. -/
theorem reverse_kl (ht : 0 < t) (hs : t < s) (hk : BoundedKL (observe M s) (observe N s)) :
    BoundedKL (observe M t) (observe N t) ∧ BoundedKL (observe N t) (observe M t) := by
  obtain ⟨d₁,b₁,h₁,g₁,w₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,h₂,_,w₂⟩ := N.two_sided_bound
  let b := max b₁ b₂
  let d := min (min d₁ d₂) 1
  have hd : 0 < d := lt_min (lt_min h₁ h₂) zero_lt_one
  have hb : 1 ≤ b := g₁.trans (le_max_left ..)
  have hw (a j) : M.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_left ..).trans ((min_le_left ..).trans (w₁ a j).1),(w₁ a j).2.trans (le_max_left ..)⟩
  have hu (a j) : N.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_left ..).trans ((min_le_right ..).trans (w₂ a j).1),(w₂ a j).2.trans (le_max_right ..)⟩
  obtain ⟨K,hK,hf⟩ := hk
  let J := max 2 (odeConstant K d b s/(s-t))
  have h : ∀ᶠ n : ℕ in atTop,
      Pin.KL (M.law n t) (N.law n t) ≤ K ∧ Pin.KL (N.law n t) (M.law n t) ≤ J := by
    filter_upwards [small_eventually (ht.trans hs) hb,hf,M.graph_full ht,N.graph_full ht]
      with n hn h' hp hq
    have h₀ : M.relative N n s ≤ K := (M.relative_eq N (N.interior hd hu hn.2)).le.trans h'.2.2
    rw [← M.relative_eq N hq,← N.relative_eq M hp]
    exact ⟨(M.relative_mono N ht hs.le hd hw hu hn.1 hn.2).trans h₀,
      N.reverse_bound M ht hs hd (min_le_right ..) hu hw hn.1 hn.2 hK h₀⟩
  constructor
  · refine ⟨K,hK,?_⟩
    filter_upwards [h,M.graph_full ht,N.graph_full ht] with n hn hp hq
    exact ⟨hp,hq,hn.1⟩
  refine ⟨J,zero_le_two.trans (le_max_left ..),?_⟩
  filter_upwards [h,M.graph_full ht,N.graph_full ht] with n hn hp hq
  exact ⟨hq,hp,hn.2⟩

theorem mutual_of_kl (ht : 0 < t) (hs : t < s) (hk : BoundedKL (observe M s) (observe N s)) :
    Mutual (observe M t) (observe N t) := by
  obtain ⟨hp,hq⟩ := M.reverse_kl N ht hs hk
  exact fun A => ⟨hq.contiguous A,hp.contiguous A⟩

theorem information_segment [DecidableEq U] (π : Grouping L U)
    (ht : 0 < t) (hs : t < s) (hj : M.SegmentBound (M.flatten π) s) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hs
  have h := M.kl_flatten π (ht.trans hv) hv' hj
  have hh := M.reverse_kl _ ht hv h
  exact ⟨hh.1,hh.2,M.mutual_of_kl _ ht hv h⟩

end SBM
end Visibility

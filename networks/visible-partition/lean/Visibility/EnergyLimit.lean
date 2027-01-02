module
public import Visibility.BoundedScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


open Ordered

theorem bridgeMoment_cont (a : L × L) : Continuous (fun μ : Law L => bridgeMoment μ a) :=
  law_cont ((middle_cont a).pow 2)

theorem bridgeMoment_pos (hu : u ∈ μ.toMeasure.support) (hi : Interior u) (a : L × L) :
    0 < bridgeMoment μ a := by
  have hn (z : Msg L) := sq_nonneg (middle z a)
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro he
  have hp : 0 < (middle u a)^2 := pow_pos (mul_pos (hi a.1) (hi a.2)) _
  exact hp.ne' (zero_on_support ((middle_cont a).pow 2) hn he.symm hu)

theorem moment_cont (k : ℕ) (i a : L × L) : Continuous (fun μ : Law L => moment M μ k i a) :=
  draws_cont (energy_cont M i a)

variable {I : Type*} {l : Filter I} [l.NeBot] {s : I → ℝ} {P : I → Law L}

theorem Bounded.limit (ht : 0 < t) (hu : u ∈ μ.toMeasure.support) (hi : Interior u)
    (hs : Tendsto s l (𝓝 t)) (hp : Tendsto P l (𝓝 μ))
    (hb : ∀ᶠ n in l, Bounded M (s n) (P n)) : Bounded M t μ := by
  obtain ⟨j,_⟩ := SBM.some_pos u
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
    (fun a => t*bridgeMoment μ a) ⟨(j,j),Finset.mem_univ _⟩
  let d := t*bridgeMoment μ a / 2
  have hx := mul_pos ht (bridgeMoment_pos hu hi a)
  have hd : 0 < d := half_pos hx
  have hc : ∀ᶠ n in l, ∀ b, d ≤ s n * bridgeMoment (P n) b := by
    apply eventually_all.mpr
    intro b
    have hlt := (half_lt_self hx).trans_le (ha b (Finset.mem_univ _))
    exact ((hs.mul ((bridgeMoment_cont b).continuousAt.tendsto.comp hp)).eventually
      (le_mem_nhds hlt))
  refine ⟨4/d,fun k i b => ?_⟩
  apply le_of_tendsto ((hs.pow k).mul ((moment_cont M k i b).continuousAt.tendsto.comp hp))
  filter_upwards [hs.eventually (lt_mem_nhds ht),hb,hc] with n hsn hbn hcn
  exact hbn.uniform M hsn.le hd hcn k i b

theorem Bounded.zero (μ : Law L) : Bounded M 0 μ := by
  let f := fun a : (L × L) × L × L => moment M μ 0 a.1 a.2
  refine ⟨∑ z, f z,fun k i a => ?_⟩
  have hh : 0 ≤ ∑ z, f z := Finset.sum_nonneg fun z _ => moment_nonneg M μ 0 z.1 z.2
  cases k with
  | zero =>
    rw [score,pow_zero,one_mul]
    change f (i,a) ≤ ∑ z, f z
    exact Finset.single_le_sum (f := f) (fun z _ => moment_nonneg M μ 0 z.1 z.2)
      (Finset.mem_univ (i,a))
  | succ k => rw [score,zero_pow (Nat.succ_ne_zero k),zero_mul];exact hh

end Walk
end Visibility

module
public import Visibility.HighOrders

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

universe v
variable [DecidableEq L]

def band (D : Dual L) (hd : 0 < d) (b r : ℝ) (N m : ℕ) :=
  ∑ k ∈ Finset.range m, ∑ i : Index L N k, sheet D hd (grid d b r i) k

theorem band_nonneg (D : Dual L) (hd : 0 < d) (b r : ℝ) (N m : ℕ) :
    0 ≤ band D hd b r N m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sheet_nonneg _ _ _ _

theorem low_sheet (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    {N m : ℕ} (hN : b ≤ d/(2*(1+r))*N) (hg : Box d b g) (hk : k < m) :
    sheet D hd g k ≤ band D hd b r N m + radius D hd b r/2*r^k := by
  obtain ⟨i,hi⟩ := grid_cover hd hr hN hg k
  apply (sheet_mesh D hd hb hr (grid_box hd hb hr i) hg hi).trans
  apply add_le_add _ le_rfl
  have he := Finset.single_le_sum (s := Finset.range m)
    (f := fun j => ∑ u : Index L N j, sheet D hd (grid d b r u) j)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sheet_nonneg _ _ _ _) (Finset.mem_range.mpr hk)
  exact (Finset.single_le_sum (f := fun u : Index L N k => sheet D hd (grid d b r u) k)
    (fun _ _ => sheet_nonneg _ _ _ _) (Finset.mem_univ i)).trans he

variable (M : SBM L)

theorem finite_reduction (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ N m : ℕ, ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (W : Side L Z) (μ ν : Law L),
      radius (gap μ ν) hd b r ≤
      2*(band (gap μ ν) hd b r N m +
        (radius (errorMap M W ht μ) hd b r + radius (errorMap M W ht ν) hd b r)) := by
  obtain ⟨m,hm⟩ := high_orders M hd hb hr hw T (show 0 < (1:ℝ)/2 by norm_num)
  have hv : 0 < d/(2*(1+r)) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(d/(2*(1+r))))
  have hn : b ≤ d/(2*(1+r))*N := by rw [mul_comm]; exact ((div_lt_iff₀ hv).mp hN).le
  refine ⟨N,m,?_⟩
  intro t ht hst Z _ W μ ν
  let D := gap μ ν
  let E := errorMap M W ht μ
  let H := errorMap M W ht ν
  have he := radius_nonneg E hd hb hr.le
  have hh := radius_nonneg H hd hb hr.le
  let B := band D hd b r N m
  have hB : 0 ≤ B := band_nonneg _ _ _ _ _ _
  suffices h : radius D hd b r ≤ radius D hd b r/2 + (B+(radius E hd b r + radius H hd b r)) by
    change radius D hd b r ≤ 2*(B+(radius E hd b r+radius H hd b r))
    linarith only [h]
  apply radius_le _ hd hb hr.le
  intro j u hu
  have hp : 1 ≤ r^j := one_le_pow₀ hr.le
  have hs := le_mul_of_one_le_right hB hp
  by_cases hj : j < m
  · have h₁ := low_sheet D hd hb hr.le hn hu hj
    change sheet D hd u j ≤ B + _ at h₁
    linarith only [h₁,hs,mul_nonneg (add_nonneg he hh) (zero_le_one.trans hp)]
  have h₂ := hm j (le_of_not_gt hj) t ht hst W μ ν u hu
  have h₃ := sheet_triangle (response M W ht μ ν) (E-H) hd u j
  have h₄ : sheet D hd u j ≤ sheet (response M W ht μ ν) hd u j + sheet (E-H) hd u j := by
    rw [show D = response M W ht μ ν + (E-H) from gap_split M W ht μ ν]
    exact h₃
  have h₅ := sheet_sub E H hd u j
  have h₆ := sheet_peak E hd hb hr.le hu j
  have h₇ := sheet_peak H hd hb hr.le hu j
  change sheet _ hd u j ≤ 1/2*radius D hd b r*r^j at h₂
  linarith only [h₂,h₄,h₅,h₆,h₇,hs,hB]

end ReplicaMetric
end Visibility

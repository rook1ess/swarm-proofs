module
public import Visibility.SpinFactor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature Finset
abbrev Profile (n : ℕ) := Fin n → ℕ
abbrev Rates (n : ℕ) := Profile n → Fin n → ℝ

variable {n m : ℕ} {a b c : ℝ} {W : Profile n → ℝ} {r s : Rates n}

def summedCross (a b : ℝ) (r s : Rates n) (x : Ends n m) :=
  crossFactor a b (r (histogram x)) (s (histogram x)) x

theorem profile_bound (hm : 0 < m)
    (hr : ∀ d i, active (r d i)) (hs : ∀ d i, active (s d i))
    (ha : 2*a ∈ Set.Ico (0:ℝ) 1) (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ d, 0 ≤ W d)
    (he : ∀ d, ∑ i, d i = 2*m → 0 < W d → a*b*overlap d (r d) (s d) ≤ 2*m*c)
    (d : Profile n) (hd : ∑ i, d i = 2*m) :
    (∑ x ∈ assignments (Slots (Fin m)) d, W (histogram x) * summedCross a b r s x) ≤
      ∑ x ∈ assignments (Slots (Fin m)) d, W (histogram x) * geomBound a b c := by
  let S := assignments (Slots (Fin m)) d
  have hi (x) (hx : x ∈ S) : histogram x = d := (mem_filter.mp hx).2
  have hl : (∑ x ∈ S, W (histogram x) * summedCross a b r s x) =
      W d * ∑ x ∈ S, crossFactor a b (r d) (s d) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [summedCross,hi x hx]
  have hu : (∑ x ∈ S, W (histogram x) * geomBound a b c) =
      W d * (S.card * geomBound a b c) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hi x hx]
  rw [hl,hu]
  rcases (hw d).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact spin_wick (by simpa using hm) (by simpa using hd) (hr d) (hs d)
    ha hb hc (by simpa using he d hd hp)

set_option maxHeartbeats 480000 in
theorem graph_wick (hm : 0 < m)
    (hr : ∀ d i, active (r d i)) (hs : ∀ d i, active (s d i))
    (ha : 2*a ∈ Set.Ico (0:ℝ) 1) (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1)
    (hw : ∀ d, 0 ≤ W d)
    (he : ∀ d, ∑ i, d i = 2*m → 0 < W d → a*b*overlap d (r d) (s d) ≤ 2*m*c) :
    multiplicity m * (∑ g : Fixed n m, W (degrees g.val) *
      (spinFactor a (r (degrees g.val)) g.val * spinFactor b (s (degrees g.val)) g.val)) ≤
        (∑ x : Ends n m, W (histogram x)) * geomBound a b c := by
  let H := fun x : Ends n m => W (histogram x) * summedCross a b r s x
  have ha' : a ∈ Set.Ico (0:ℝ) 1 := by constructor <;> linarith [ha.1,ha.2]
  have hb' : b ∈ Set.Ico (0:ℝ) 1 := by constructor <;> linarith [hb.1,hb.2]
  have hH (x) : 0 ≤ H x :=
    mul_nonneg (hw _) (cross_nonneg ha' hb' _ _ x)
  refine (assignment_bound (F := fun g : Graph n => W (degrees g) *
    (spinFactor a (r (degrees g)) g * spinFactor b (s (degrees g)) g)) hH ?_).trans ?_
  · intro p
    dsimp only [H,summedCross]
    rw [degree_encode,factor_encode]
  let S := univ.image (histogram (I := Slots (Fin m)) (X := Fin n))
  have hS (x : Ends n m) (_ : x ∈ univ) : histogram x ∈ S := mem_image_of_mem _ (mem_univ _)
  rw [Finset.sum_mul,← sum_fiberwise_of_maps_to hS H,← sum_fiberwise_of_maps_to hS
    (fun x => W (histogram x)*geomBound a b c)]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  exact profile_bound hm hr hs ha hb hc hw he (histogram x) (by
    rw [histogram_sum];simp [Slots,mul_comm])

end Listing
end Visibility

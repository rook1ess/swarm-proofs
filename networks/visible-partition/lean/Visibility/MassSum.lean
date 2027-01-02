module
public import Visibility.GraphWick
public import Visibility.ProfileMass

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature Finset

variable {n m : ℕ} {Y : Type*} [Fintype Y]
    (P : FiniteLaw Y) (w : Y → Fin n → ℝ)

def baseMass (m : ℕ) (d : Profile n) := P.expect (fun y => baseTerm (w y) m d)
def countMass (m : ℕ) := P.expect (fun y => countTerm (w y) m)

theorem mass_sum (m : ℕ) :
    (∑ x : Ends n m, baseMass P w m (histogram x)) = multiplicity m * countMass P w m := by
  unfold baseMass
  rw [← expect_fintype_sum P (fun x : Ends n m => fun y => baseTerm (w y) m (histogram x))]
  simp only [all_sequences,expect_mul_left,countMass]

theorem count_sum (S : Finset ℕ) : ∑ m ∈ S, countMass P w m ≤ 1 := by
  unfold countMass
  rw [← expect_sum P S (fun m y => countTerm (w y) m)]
  exact (expect_mono P (fun y => count_total (w y) S)).trans_eq (P.expect_const 1)

theorem count_pos (m : ℕ) : 0 ≤ countMass P w m := by
  apply P.expect_nonneg
  intro y
  have := mass_nonneg (w y)
  unfold countTerm
  positivity

theorem base_nonneg (hw : ∀ y i, 0 ≤ w y i) (m : ℕ) (d : Profile n) :
    0 ≤ baseMass P w m d :=
  P.expect_nonneg fun y => div_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg (fun i _ => pow_nonneg (hw y i) _))) (by positivity)

theorem graph_by_count (F : Graph n → ℝ) :
    (∑ g, F g) = ∑ m ∈ univ.image (count (n := n)), ∑ g : Fixed n m, F g.val := by
  have H (g : Graph n) (_ : g ∈ univ) : count g ∈ univ.image count :=
    mem_image_of_mem _ (mem_univ _)
  rw [← sum_fiberwise_of_maps_to H F]
  exact Finset.sum_congr rfl fun m _ =>
    Finset.sum_subtype _ (p := fun g => count g = m) (by simp) _

theorem multiplicity_pos (m : ℕ) : 0 < multiplicity m := by
  unfold multiplicity
  positivity

theorem geom_pos {a b c : ℝ} (ha : 2*a ∈ Set.Ico (0:ℝ) 1)
    (hb : 2*b ∈ Set.Ico (0:ℝ) 1) (hc : c ∈ Set.Ico (0:ℝ) 1) : 0 < geomBound a b c :=
  div_pos (div_pos (div_pos zero_lt_one (sub_pos.mpr ha.2))
    (sub_pos.mpr hb.2)) (sub_pos.mpr hc.2)

end Listing
end Visibility

module
public import Visibility.OuterMean
public import Visibility.ProductDiff

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {V : Finset (Fin n)} {w : ℕ → ℝ} {s : Finset (Edge n)}

def decoration (w : ℕ → ℝ) (V : Finset (Fin n)) (g : Graph n) :=
  ∏ i ∈ V, mark w V i g

def adorned (w : ℕ → ℝ) (s : Finset (Edge n)) (V : Finset (Fin n)) (g : Graph n) :=
  event s g * decoration w V g

theorem decoration_unit (hw : UnitWeight w) (V : Finset (Fin n)) (g : Graph n) :
    decoration w V g ∈ Set.Icc (0:ℝ) 1 := bounded_prod fun _ _ => hw _

theorem mark_coords (w : ℕ → ℝ) (V : Finset (Fin n)) (i : Fin n) :
    OnCoords (mark w V i) (outward V i) := by
  intro g h he
  exact congrArg w (Finset.sum_congr rfl fun e hk => by rw [he e hk])

theorem decoration_out (w : ℕ → ℝ) (V : Finset (Fin n)) :
    OnCoords (decoration w V) (internal V)ᶜ := by
  intro g h he
  exact Finset.prod_congr rfl fun i _ =>
    mark_coords _ _ _ g h fun e hk => he e (Finset.mem_compl.mpr (outward_iff.mp hk).2)

theorem event_coords (s : Finset (Edge n)) : OnCoords (event s) s :=
  fun _ _ h => Finset.prod_congr rfl fun e he => congrArg bit (h e he)

theorem event_formula {p : Edge n → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (s : Finset (Edge n)) :
    (coins p).expect (event s) = ∏ e ∈ s, p e := by
  let f := fun e : Edge n => fun b => if e ∈ s then bit b else 1
  have he (g : Graph n) : event s g = ∏ e, f e (g e) := by
    simp only [event,f,Finset.prod_ite_mem,Finset.univ_inter]
  have hc (e : Edge n) : (coin (p e)).expect (f e) = if e ∈ s then p e else 1 := by
    rw [coin_mean (hp e)]
    by_cases h : e ∈ s <;> simp [f,h,bit]
  rw [funext he,coins,expect_pi_product _ f]
  simp only [hc,Finset.prod_ite_mem,Finset.univ_inter]

theorem decoration_mean (p : Edge n → ℝ) (w : ℕ → ℝ) (V : Finset (Fin n)) :
    (coins p).expect (decoration w V) = ∏ i ∈ V, (coins p).expect (mark w V i) :=
  factor _ (outward V) (mark w V) V (mark_coords _ _)
    (fun _ hi _ hj => outward_disjoint hi hj)

theorem adorned_mean {p : Edge n → ℝ} (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1)
    (w : ℕ → ℝ) (hs : s ⊆ internal V) :
    (coins p).expect (adorned w s V) =
      (∏ e ∈ s, p e)*(∏ i ∈ V, (coins p).expect (mark w V i)) := by
  have hd : Disjoint s (internal V)ᶜ :=
    Finset.disjoint_left.mpr fun e he h => (Finset.mem_compl.mp h) (hs he)
  rw [← event_formula hp,← decoration_mean]
  exact independent_functions _ _ _ hd (event_coords s) (decoration_out _ _)

end Weighted
end Visibility

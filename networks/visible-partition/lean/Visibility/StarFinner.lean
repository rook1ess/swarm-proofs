module
public import Visibility.Products

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Function
variable {n : ℕ} (p : Edge n → FiniteLaw Bool)

def LocalStar (i : Fin n) (f : Graph n → ℝ) :=
  ∀ (x : Graph n) (e : Edge n) (u : Bool), e.val.1 ≠ i → e.val.2 ≠ i → f (update x e u) = f x

def outside (e : Edge n) := (Finset.univ.erase e.val.1).erase e.val.2

theorem prod_ends (e : Edge n) (v : Fin n → ℝ) :
    (∏ i, v i) = v e.val.1 * v e.val.2 * ∏ i ∈ outside e, v i := by
  rw [← Finset.mul_prod_erase _ v (Finset.mem_univ e.val.1)]
  have hh : e.val.2 ∈ Finset.univ.erase e.val.1 :=
    Finset.mem_erase.mpr ⟨e.property.ne',Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ v hh,mul_assoc]
  rfl

def collapseEdge (e : Edge n) (f : Graph n → ℝ) (x : Graph n) :=
  (p e).l2 fun v => f (update x e v)

theorem still_star {i : Fin n} {f : Graph n → ℝ} (h : LocalStar i f) (e : Edge n) :
    LocalStar i (collapseEdge p e f) := by
  intro x a u h₁ h₂
  unfold collapseEdge
  apply congrArg ((p e).l2)
  funext v
  by_cases he : a = e
  · subst a; rw [update_idem]
  rw [update_comm he]
  exact h _ a u h₁ h₂

theorem reduce_edge (e : Edge n) {f : Fin n → Graph n → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (hl : ∀ i, LocalStar i (f i)) (x : Graph n) :
    (p e).expect (fun u => ∏ i, f i (update x e u)) ≤ ∏ i, collapseEdge p e (f i) x := by
  have hs (i) (hi : i ∈ outside e) (u : Bool) : f i (update x e u) = f i x := by
    obtain ⟨h₂,h⟩ := Finset.mem_erase.mp hi
    exact hl i x e u (Finset.mem_erase.mp h).1.symm h₂.symm
  let c := ∏ i ∈ outside e, f i x
  have hv (u) : (∏ i, f i (update x e u)) =
      f e.val.1 (update x e u) * f e.val.2 (update x e u) * c := by
    rw [prod_ends e]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => hs i hi u)
  have hc : (∏ i ∈ outside e, collapseEdge p e (f i) x) = c := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [collapseEdge,l2,hs i hi,expect_const,Real.sqrt_sq (hf i x)]
  simp_rw [hv]
  rw [prod_ends e,expect_mul_right,hc]
  exact mul_le_mul_of_nonneg_right ((p e).expect_mul_le_l2 _ _)
    (Finset.prod_nonneg fun i _ => hf i x)

theorem finner_aux (s : Finset (Edge n)) (f : Fin n → Graph n → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hl : ∀ i, LocalStar i (f i)) (hs : ∀ i, OnCoords (f i) s) :
    (pi p).expect (fun x => ∏ i, f i x) ≤ ∏ i, (pi p).l2 (f i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let x : Graph n := fun _ => false
    have h (i) : f i = fun _ => f i x := funext fun y => hs i y x (by simp)
    have he : (fun y => ∏ i, f i y) = fun _ => ∏ i, f i x :=
      funext fun y => Finset.prod_congr rfl fun i _ => congrFun (h i) y
    rw [he,expect_const]
    apply le_of_eq
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa only [l2,expect_const,Real.sqrt_sq (hf i x)] using
      (congrArg ((pi p).l2) (h i)).symm
  | @insert e s _ ih =>
    let F := fun i => collapseEdge p e (f i)
    have hF (i) : OnCoords (F i) s := by
      intro x y h
      apply congrArg ((p e).l2)
      funext v
      apply hs i
      intro a ha
      by_cases he : a = e
      · subst a; simp
      rw [update_of_ne he,update_of_ne he]
      exact h _ ((Finset.mem_insert.mp ha).resolve_left he)
    have hn (i) : (pi p).l2 (F i) = (pi p).l2 (f i) := by
      unfold l2
      simp only [F,collapseEdge,l2_sq]
      exact congrArg Real.sqrt (average_invariant p e (fun x => f i x ^ 2))
    rw [← average_invariant p e]
    apply (expect_mono _ (reduce_edge p e hf hl)).trans
    exact (ih F (fun i x => l2_nonneg _ _) (fun i => still_star p (hl i) e) hF).trans_eq
      (Finset.prod_congr rfl fun i _ => hn i)

/-- Each edge enters at most the two factors at its endpoints. -/
theorem star_product (f : Fin n → Graph n → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hl : ∀ i, LocalStar i (f i)) :
    (pi p).expect (fun x => ∏ i, f i x) ≤ ∏ i, (pi p).l2 (f i) :=
  finner_aux p Finset.univ f hf hl
    (fun i _ _ h => congrArg (f i) (funext fun e => h e (Finset.mem_univ _)))

end NoiseFloor
end Visibility

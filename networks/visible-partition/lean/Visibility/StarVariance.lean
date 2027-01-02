module
public import Visibility.LabelStars

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Dissipation
open NoiseFloor Function Real Astra.Binary
variable {n : ℕ} {p : Edge n → FiniteLaw Bool} {R : Fin n → Graph n → ℝ} {C : ℝ}

theorem sum_ends (e : Edge n) (v : Fin n → ℝ) :
    (∑ i, v i) = v e.val.1 + v e.val.2 + ∑ i ∈ outside e, v i := by
  rw [← Finset.add_sum_erase _ v (Finset.mem_univ e.val.1)]
  have hh : e.val.2 ∈ Finset.univ.erase e.val.1 :=
    Finset.mem_erase.mpr ⟨e.property.ne',Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ v hh,add_assoc]
  rfl

theorem square_ends (e : Edge n) (v : Fin n → ℝ)
    (h : ∀ j, e.val.1 ≠ j → e.val.2 ≠ j → v j = 0) :
    (∑ i, v i)^2 ≤ 2*∑ i, (v i)^2 := by
  have he (j) (hj : j ∈ outside e) : v j = 0 := by
    obtain ⟨h₂,h'⟩ := Finset.mem_erase.mp hj
    exact h j (Finset.mem_erase.mp h').1.symm h₂.symm
  rw [sum_ends e,sum_ends e,Finset.sum_eq_zero he,
    Finset.sum_eq_zero (s := outside e) (f := fun i => v i ^ 2)
      (fun j hj => by rw [he j hj];norm_num)]
  linarith [sq_nonneg (v e.val.1 - v e.val.2)]

def total (R : Fin n → Graph n → ℝ) (g : Graph n) := ∑ i, R i g

theorem star_coord (h : ∀ i, LocalStar i (R i)) (e : Edge n) (x : Graph n)
    (Q : FiniteLaw Bool) :
    Q.covariance (fun a => total R (update x e a)) (fun a => total R (update x e a)) ≤
    2*∑ i, Q.covariance (fun a => R i (update x e a)) (fun a => R i (update x e a)) := by
  simp only [covariance_centered,total,expect_fintype_sum,← Finset.sum_sub_distrib,← sq]
  rw [← expect_fintype_sum,← expect_mul_left]
  apply expect_mono
  intro a
  apply square_ends e
  intro j hj hk
  simp only [h j x e _ hj hk,expect_const,sub_self]

theorem averaged_star (p : Edge n → FiniteLaw Bool) (e : Edge n) {j : Fin n}
    {f : Graph n → ℝ} (h : LocalStar j f) : LocalStar j (average p e f) := by
  intro x a u h₁ h₂
  unfold average
  apply expect_congr
  intro v
  by_cases he : a = e
  · subst a; rw [update_idem]
  rw [update_comm he]
  exact h _ a u h₁ h₂

theorem star_variance_aux (p : Edge n → FiniteLaw Bool)
    (s : Finset (Edge n)) (h : ∀ i, LocalStar i (R i))
    (hs : ∀ i, OnCoords (R i) s) :
    (pi p).covariance (total R) (total R) ≤
      2*∑ i, (pi p).covariance (R i) (R i) := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    let x : Graph n := fun _ => false
    have he (i) : R i = fun _ => R i x := funext fun y => hs i y x (by simp)
    have ha : total R = fun _ => total R x := by
      funext y; exact Finset.sum_congr rfl fun i _ => hs i y x (by simp)
    have hz (i) : (pi p).covariance (R i) (R i) = 0 := by rw [he i];simp [covariance]
    rw [ha]
    simp only [hz,Finset.sum_const_zero,mul_zero]
    simp [covariance]
  | @insert e s he ih =>
    let F := fun i => average p e (R i)
    have hr : average p e (total R) = total F := by
      funext x; simp only [average,total,F,expect_fintype_sum]
    have h₁ := expect_mono (pi p) fun x => star_coord h e x (p e)
    rw [expect_mul_left,expect_fintype_sum] at h₁
    have h₂ := ih (R := F) (fun i => averaged_star p e (h i)) (fun i => coords_avg p (hs i))
    rw [var_split p e,hr]
    conv_rhs => arg 2;arg 2;ext i;rw [var_split p e]
    rw [Finset.sum_add_distrib,mul_add]
    exact add_le_add h₁ h₂

theorem star_variance (p : Edge n → FiniteLaw Bool) (h : ∀ i, LocalStar i (R i)) :
    (pi p).covariance (total R) (total R) ≤
      2*∑ i, (pi p).covariance (R i) (R i) :=
  star_variance_aux p Finset.univ h
    (fun i _ _ he => congrArg (R i) (funext fun l => he l (Finset.mem_univ _)))

end Dissipation
end Visibility

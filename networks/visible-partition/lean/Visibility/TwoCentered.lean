module
public import Visibility.CenteredGram

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Function
variable {X I A J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
  {b c : ℝ} {u v : I → A → ℝ} {g : J → I → A → ℝ}

theorem two_centered (hu : ∀ i a, |u i a| ≤ b) (hv : ∀ i a, |v i a| ≤ b)
    {Z : X → ℝ} (hz : ∀ x, |Z x| ≤ c) :
    p.expect (fun i => p.expect fun j =>
      (P.expect fun x => centered V P u i x * centered V P v j x * Z x)^2) ≤
    c^2*(b^4*(Fintype.card A:ℝ)^2 * dependence p V P) := by
  rw [gram_flip]
  let U := gram p (centered V P u)
  let W := gram p (centered V P v)
  have h (x y) :
      U x y*W x y*(Z x*Z y) ≤ c^2/2*((U x y)^2+(W x y)^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul]
    have he : |Z x| * |Z y| ≤ c^2 :=
      (mul_le_mul (hz x) (hz y) (abs_nonneg _) ((abs_nonneg _).trans (hz x))).trans_eq (sq _).symm
    have hf : |U x y| * |W x y| ≤ ((U x y)^2+(W x y)^2)/2 := by
      nlinarith [sq_nonneg (|U x y| - |W x y|),sq_abs (U x y),sq_abs (W x y)]
    exact (mul_le_mul hf he (by positivity) (by positivity)).trans_eq (by ring)
  apply (twice_mono P h).trans
  have h₁ := gram_control p V P hu
  have h₂ := gram_control p V P hv
  unfold twice at *
  simp only [expect_mul_left,expect_add,U,W]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ c^2/2)).trans_eq (by ring)

def marked (u : I → A → ℝ) (g : J → I → A → ℝ) (s : Finset J) (z : J → I) (i : I) :=
  P.expect (fun x => centered V P u i x * actualProd V g s z x)

omit [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] [DecidableEq J] in
theorem marked_nil (u : I → A → ℝ) (g : J → I → A → ℝ) (z : J → I) (i : I) :
    marked V P u g ∅ z i = 0 := by
  simp [marked,actualProd,centered]

omit [Fintype A] [DecidableEq A] [Fintype X] [Fintype I] [Fintype J] in
theorem prod_update (g : J → I → A → ℝ) {s : Finset J} {j : J}
    (hj : j ∉ s) (z : J → I) (a : I) (x : X) :
    actualProd V g (insert j s) (update z j a) x =
      g j a (V a x) * actualProd V g s z x := by
  rw [actualProd,Finset.prod_insert hj,update_self,actualProd]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (show k ≠ j by rintro rfl;exact hj hk)]

omit [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] in
theorem marked_step (u : I → A → ℝ) (g : J → I → A → ℝ) {s : Finset J} {j : J}
    (hj : j ∉ s) (z : J → I) (a i : I) :
    marked V P u g (insert j s) (update z j a) i =
    P.expect (fun x => centered V P u i x * centered V P (g j) a x * actualProd V g s z x) +
    (P.expect (fun x => g j a (V a x))) * marked V P u g s z i := by
  rw [marked,marked,← expect_mul_left,← expect_add]
  apply expect_congr
  intro x
  rw [prod_update V g hj]
  unfold centered
  ring

end Pin
end Visibility

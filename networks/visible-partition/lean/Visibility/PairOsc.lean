module
public import Visibility.SampleAverage
public import Astra.ProductChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open Function
variable {X : Type*} [Fintype X] {m : ℕ} {b : ℝ} {f : X → X → ℝ}

theorem iid_pair (P : FiniteLaw X) (i j : Fin m) (h : i ≠ j) (g : X → X → ℝ) :
    (FiniteLaw.pi (fun _ : Fin m => P)).expect (fun x => g (x i) (x j)) =
      P.expect (fun u => P.expect (g u)) := by
  rw [← average_invariant (fun _ : Fin m => P) j]
  unfold average
  simp only [update_self,update_of_ne h]
  exact iid_mean P (fun a => P.expect (g a)) i

def oriented (f : X → X → ℝ) (x : Labels m X) : ℝ :=
  ∑ e : Edge m, f (x e.val.1) (x e.val.2)

theorem oriented_mean (P : FiniteLaw X) (f : X → X → ℝ) :
    2 * (FiniteLaw.pi (fun _ : Fin m => P)).expect (oriented f) =
    ((m:ℝ)^2-m) * P.expect (fun u => P.expect (f u)) := by
  let a := P.expect (fun u => P.expect (f u))
  have he := edge_sum (n := m) (fun _ _ => a) (fun _ _ => rfl)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hm (e : Edge m) := iid_pair P _ _ (ne_of_lt e.property) f
  unfold oriented
  simp only [expect_fintype_sum,hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change 2*((Fintype.card (Edge m):ℝ)*a) = _*a
  linarith

omit [Fintype X] in
theorem oriented_osc (hb : 0 ≤ b) (hf : ∀ x y, f x y ∈ Set.Icc (0:ℝ) b) :
    Osc (oriented (m := m) f) (fun _ => (m:ℝ)*b) := by
  intro x i a c
  let z := fun j : Fin m => if i = j then b else 0
  have hz (j) : 0 ≤ z j := by unfold z; split <;> first | exact hb | exact le_rfl
  let v := fun t (e : Edge m) => f ((update x i t) e.val.1) ((update x i t) e.val.2)
  have h (e : Edge m) : |v a e - v c e| ≤ z e.val.1 + z e.val.2 := by
    have hd : |v a e - v c e| ≤ b := by
      have ha : v a e ∈ Set.Icc (0:ℝ) b := hf _ _
      have hc : v c e ∈ Set.Icc (0:ℝ) b := hf _ _
      exact abs_le.mpr ⟨by linarith [ha.1,hc.2],by linarith [ha.2,hc.1]⟩
    have hzi : z i = b := by simp [z]
    by_cases h₁ : e.val.1 = i
    · rw [h₁,hzi]; exact hd.trans (le_add_of_nonneg_right (hz _))
    by_cases h₂ : e.val.2 = i
    · rw [h₂,hzi]; exact hd.trans (le_add_of_nonneg_left (hz _))
    simp only [v,update_of_ne h₁,update_of_ne h₂,sub_self,abs_zero]
    exact add_nonneg (hz _) (hz _)
  unfold oriented
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun e _ => h e)).trans
  have he := edge_sum (fun j k => z j+z k) (fun j k => add_comm _ _)
  have hd : ∑ j, z j = b := by simp [z]
  have hs : (∑ j, ∑ k, (z j + z k)) = (m:ℝ)*b + (m:ℝ)*b := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,hd]
  rw [hs] at he
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => add_nonneg (hz j) (hz j))]

end RecoveryFit
end Visibility

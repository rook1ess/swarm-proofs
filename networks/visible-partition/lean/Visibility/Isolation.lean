module
public import Visibility.JointVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Function
variable {L : Type*} {n : ℕ}

def touches (i : Fin n) (e : Edge n) := e.val.1 = i ∨ e.val.2 = i
instance (i : Fin n) (e : Edge n) : Decidable (touches i e) := by unfold touches; infer_instance

def vacant (i : Fin n) (e : Edge n) (b : Bool) : ℝ :=
  if touches i e then (if b then 0 else 1) else 1

def isolate : Algorithm := fun n g i =>
  ⟨∏ e : Edge n, vacant i e (g e),by
    have he (e : Edge n) : vacant i e (g e) ∈ Set.Icc (0:ℝ) 1 := by
      unfold vacant
      split
      · split <;> simp
      · simp
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (Finset.prod_nonneg fun e _ => (he e).1),
      (Finset.prod_le_prod₀ (fun e _ => (he e).1) (fun e _ => (he e).2)).trans_eq
        Finset.prod_const_one⟩⟩

theorem isolate_local (g : Graph n) (e : Edge n) (i : Fin n) (a b : Bool)
    (h : ¬touches i e) :
    (isolate n (update g e a) i).val = (isolate n (update g e b) i).val := by
  apply Finset.prod_congr rfl
  intro d _
  by_cases hd : d = e
  · subst d; simp [vacant,h]
  · simp [update_of_ne hd]

theorem isolate_changes {f : L → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) (n : ℕ) :
    Changes (signedSum f (isolate n)) (4*B) := by
  have hz (x : Labels n L) (g : Graph n) (i : Fin n) :
      |(isolate n g i).val * f (x i)| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (score_le _ _ _)).trans (hf _)
  have hd (x y : Labels n L) (g h : Graph n) (i : Fin n) :
      |(isolate n g i).val*f (x i) - (isolate n h i).val*f (y i)| ≤ 2*B :=
    (abs_sub _ _).trans (by linarith [hz x g i,hz y h i])
  constructor
  · intro x g e a b
    simp only [signedSum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ i : Fin n, ((if e.val.1 = i then 2*B else 0) +
      (if e.val.2 = i then 2*B else 0)))
    · refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : touches i e
      · apply (hd _ _ _ _ _).trans
        rcases h with h|h <;> rw [ite_eq_left h] <;> split <;> linarith
      · simp only [isolate_local g e i a b h,sub_self,abs_zero]
        split <;> split <;> linarith
    · rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq]
      linarith
  · intro g x i a b
    simp only [signedSum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ j : Fin n, if i = j then 2*B else 0)
    · refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact hd _ _ _ _ _
      · rename_i h
        simp [update_of_ne (Ne.symm h)]
    · rw [Fintype.sum_ite_eq]; linarith

/-- The incident edges of one vertex are indexed exactly by the other n−1
vertices. This lemma retains the strict ordering convention used in the graph. -/
theorem incident_product (i : Fin n) (F : Fin n → Fin n → ℝ)
    (hs : ∀ a b, F a b = F b a) :
    (∏ e : Edge n, if touches i e then F e.val.1 e.val.2 else 1) =
      ∏ j ∈ Finset.univ.erase i, F i j := by
  rw [← Finset.prod_filter (touches i) (fun e => F e.val.1 e.val.2)]
  symm
  let E := fun j : Fin n => fun h : j ∈ Finset.univ.erase i =>
    if hj : i < j then (⟨(i,j),hj⟩ : Edge n) else
      ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hj) (Finset.mem_erase.mp h).1⟩
  let V := fun e : Edge n => if e.val.1 = i then e.val.2 else e.val.1
  refine Finset.prod_bij' E (fun e _ => V e) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    unfold E
    split <;> simp [touches]
  · rintro ⟨⟨a,b⟩,hab⟩ h
    change a < b at hab
    simp only [V,Finset.mem_erase,Finset.mem_univ,and_true]
    split <;> omega
  · intro j hj
    have h := (Finset.mem_erase.mp hj).1
    unfold E
    split <;> simp [V,h]
  · rintro ⟨⟨a,b⟩,hab⟩ h
    change a < b at hab
    have hi : a = i ∨ b = i := (Finset.mem_filter.mp h).2
    rcases hi with rfl|rfl
    · simp [E,V,hab]
    · simp [E,V,hab.ne,not_lt.mpr hab.le]
  · intro j hj
    unfold E
    split
    · rfl
    · exact hs i j

namespace SBM
variable [Fintype L] (M : SBM L) {t : ℝ}

theorem isolate_given (x : Labels n L) (i : Fin n)
    (h : ∀ e, M.rate t x e ∈ Set.Icc (0 : ℝ) 1) :
    (M.channel t x).expect (fun g => (isolate n g i).val) =
      ∏ j ∈ Finset.univ.erase i, (1 - t*M.kernel (x i) (x j)/n) := by
  apply (M.toModel.independent_edges t x (vacant i)).trans
  rw [← incident_product i (fun a b => 1 - t*M.kernel (x a) (x b)/n)
    (fun a b => by rw [M.symmetric (x a) (x b)])]
  apply Finset.prod_congr rfl
  intro e _
  rw [coin_mean (h e)]
  by_cases hh : touches i e <;> simp [vacant,hh,Model.rate]

end SBM
end Visibility

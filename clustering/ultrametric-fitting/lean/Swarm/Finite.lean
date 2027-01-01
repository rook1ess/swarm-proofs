module
public import Swarm.Cuts

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {L : Finset ℝ}

/-- Split each atom by applying a monotone 1-Lipschitz map to the CDF.
This includes atoms crossing an endpoint of a band. -/
theorem split_mass (F : ℝ → ℝ) (hz : F 0 = 0)
    (hf : ∀ a b, a ≤ b → 0 ≤ F b - F a ∧ F b - F a ≤ b - a)
    (p : ℝ → ℝ) (hp : ∀ h ∈ L, 0 ≤ p h) :
    ∃ q : ℝ → ℝ, (∀ h ∈ L, 0 ≤ q h ∧ q h ≤ p h) ∧
      (∑ h ∈ L, q h) = F (∑ h ∈ L, p h) ∧
      ∀ s : ℝ, (∑ h ∈ L, if h ≤ s then q h else 0) =
        F (∑ h ∈ L, if h ≤ s then p h else 0) := by
  induction L using Finset.induction_on_max with
  | empty => exact ⟨p,by simp [hz]⟩
  | insert a S lt ih =>
    have ha : a ∉ S := fun h => (lt a h).false
    obtain ⟨q,hq,ht,hc⟩ := ih fun h hh => hp h (mem_insert_of_mem hh)
    let r := Function.update q a (F (p a + ∑ i ∈ S, p i) - F (∑ i ∈ S, p i))
    have eq (h) (hh : h ∈ S) : r h = q h := Function.update_of_ne (lt h hh).ne _ _
    have et : (∑ i ∈ insert a S, r i) = F (∑ i ∈ insert a S, p i) := by
      rw [sum_insert ha,sum_insert ha,sum_congr rfl eq,ht]
      simp [r]
    refine ⟨r,?_,et,?_⟩
    · intro h hh
      rcases mem_insert.mp hh with rfl | hh
      · simp only [r,Function.update_self]
        have u := hf (∑ i ∈ S, p i) (p h + ∑ i ∈ S, p i)
          (le_add_of_nonneg_left (hp _ (mem_insert_self ..)))
        simpa using u
      · rw [eq _ hh]; exact hq _ hh
    · intro s
      by_cases hn : a ≤ s
      · have hm : ∀ i ∈ insert a S, i ≤ s := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact hn
          · exact (lt i hi).le.trans hn
        rw [sum_ite_of_true hm,sum_ite_of_true hm,et]
      · rw [sum_insert ha,sum_insert ha,ite_eq_right hn,ite_eq_right hn,zero_add,zero_add,← hc]
        exact sum_congr rfl fun i hi => by rw [eq i hi]

/-- One length per grid cut. The highest cut can have length zero. -/
theorem widths (L : Finset ℝ) (hL : L.Nonempty) :
    ∃ w : ℝ → ℝ, (∀ r ∈ L, 0 ≤ w r) ∧ ∀ u ∈ L,
      (∑ r ∈ L, if r < u then w r else 0) = u - L.min' hL := by
  induction L using Finset.induction_on_min with
  | empty => simp at hL
  | insert a S lt ih =>
    have ha : a ∉ S := fun h => (lt a h).false
    have he : (insert a S).min' hL = a := by
      refine le_antisymm (min'_le _ _ (mem_insert_self ..)) (le_min' _ _ _ ?_)
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (lt i hi).le
    rw [he]
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨w,hw,hc⟩ := ih hs
    let v := Function.update w a (S.min' hs - a)
    have eq (h) (hh : h ∈ S) : v h = w h := Function.update_of_ne (lt h hh).ne' _ _
    refine ⟨v,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [v] using (lt _ (S.min'_mem hs)).le
      · rw [eq _ hi]; exact hw _ hi
    · intro u hu
      rw [sum_insert ha]
      rcases mem_insert.mp hu with rfl | hu
      · rw [sum_eq_zero fun i hi => ite_eq_right (lt i hi).not_gt]; simp
      · have eq' : (∑ i ∈ S, if i < u then v i else 0) =
            ∑ i ∈ S, if i < u then w i else 0 := sum_congr rfl fun i hi => by rw [eq i hi]
        rw [ite_eq_left (lt _ hu),eq',hc _ hu]
        simp only [v,Function.update_self]
        ring

theorem lengths (L : Finset ℝ) (hL : L.Nonempty) :
    ∃ w : ℝ → ℝ, (∀ r ∈ L, 0 ≤ w r) ∧ ∀ a ∈ L, ∀ b ∈ L,
      (∑ r ∈ L, if a ≤ r ∧ r < b then w r else 0) = max (b-a) 0 := by
  obtain ⟨w,hw,hc⟩ := widths L hL
  refine ⟨w,hw,fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hab
  · rw [max_eq_left (sub_nonneg.mpr hab),show b-a = (b - L.min' hL) - (a - L.min' hL) by ring,
        ← hc _ hb,← hc _ ha,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> grind
  · rw [max_eq_right (sub_nonpos.mpr hab)]
    exact sum_eq_zero fun i _ => ite_eq_right (by grind)

/-- Finite double-height summation, including the two cuts in the same grid interval. -/
theorem square_lift {α : Type} (I : Finset α) (a b z : α → ℝ)
    (hL : L.Nonempty) (ha : ∀ i ∈ I, a i ∈ L) (hb : ∀ i ∈ I, b i ∈ L)
    (h : ∀ s ∈ L, ∀ t ∈ L, s ≤ t →
      (∑ i ∈ I, if a i ≤ s ∧ t < b i then z i else 0) ≤ 0) :
    (∑ i ∈ I, z i * max (b i - a i) 0 ^ 2) ≤ 0 := by
  obtain ⟨w,hw,hlen⟩ := lengths L hL
  have one (i) (hi : i ∈ I) : z i * max (b i - a i) 0 ^ 2 =
      ∑ s ∈ L, ∑ t ∈ L, w s * w t *
        (if a i ≤ min s t ∧ max s t < b i then z i else 0) := by
    rw [← hlen _ (ha i hi) _ (hb i hi),sq,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [le_min_iff,max_lt_iff]
    split_ifs <;> first | ring1 | grind
  rw [sum_congr rfl one,sum_comm]
  apply sum_nonpos
  intro s hs
  rw [sum_comm]
  apply sum_nonpos
  intro t ht
  rw [← mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw _ hs) (hw _ ht)) ?_
  apply h _ _ _ _ (min_le_max ..)
  · rcases min_choice s t with e | e <;> rwa [e]
  · rcases max_choice s t with e | e <;> rwa [e]

#print axioms split_mass
#print axioms square_lift
end Fit
end
end

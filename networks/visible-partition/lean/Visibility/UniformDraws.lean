module
public import Visibility.SparseBudget
public import Visibility.Recovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {I : Type*} [DecidableEq I]

theorem move_subset (s t : Finset I) (h : s.card ≤ t.card) :
    ∃ e : Equiv.Perm I, ∀ i ∈ s, e i ∈ t := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    obtain ⟨e,he⟩ := ih (t.erase b) (by rw [Finset.card_erase_of_mem hb]; omega)
    refine ⟨e.trans (Equiv.swap (e a) b),fun i hi => ?_⟩
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rwa [Equiv.swap_apply_left]
    obtain ⟨hn,h'⟩ := Finset.mem_erase.mp (he i hi)
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne (show i ≠ a from fun h => ha (h ▸ hi))) hn]
    exact h'

variable [Fintype I] [Nonempty I]

def missing (r : ℕ) (l : List I) : ℝ := (r - l.toFinset.card : ℕ)

/-- Before r distinct coordinates have arrived, a fresh draw
decreases the expected number still needed by at least one half. -/
theorem drift {r : ℕ} (hr : 2*r ≤ Fintype.card I) (l : List I)
    (hl : l.toFinset.card < r) :
    2 * (uniform I).expect (fun i => missing r (i::l)) ≤ 2*missing r l - 1 := by
  let S := l.toFinset
  have he (i : I) : missing r (i::l) = missing r l - 1 + (if i ∈ S then 1 else 0) := by
    have h' : S.card < r := hl
    simp only [missing,List.toFinset_cons,← show S = l.toFinset from rfl]
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi,ite_eq_left hi]; ring
    rw [Finset.card_insert_of_notMem hi,ite_eq_right hi,Nat.cast_sub (by omega : S.card + 1 ≤ r),
      Nat.cast_sub h'.le,Nat.cast_succ]
    ring
  simp only [he,expect_add,expect_const]
  have ha : (uniform I).expect (fun i => if i ∈ S then 1 else 0) =
      (S.card:ℝ)/Fintype.card I := by
    rw [expect_uniform]
    simp
  rw [ha]
  have hh : 2*(S.card:ℝ)/Fintype.card I ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (by change S.card < r at hl; omega : 2*S.card ≤ Fintype.card I)
  rw [mul_div_assoc] at hh
  linarith

theorem cover_sum {r : ℕ} (hr : 2*r ≤ Fintype.card I) (U : List I → ℕ → ℝ)
    (hs : ∀ l k, U l (k+1) = (uniform I).expect (fun i => U (i::l) k))
    (h₀ : ∀ l, 0 ≤ U l 0) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ l : List I, r ≤ l.toFinset.card → v ≤ U l 0) (m : ℕ) (l : List I) :
    ((m:ℝ) - 2 * missing r l) * v ≤ ∑ k ∈ Finset.range m, U l k := by
  induction m generalizing l with
  | zero =>
    have hm : 0 ≤ missing r l := Nat.cast_nonneg _
    simp only [Nat.cast_zero,zero_sub,Finset.range_zero,Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hv
  | succ m ih =>
    rw [Finset.sum_range_succ',Nat.cast_succ]
    simp only [hs,← expect_sum]
    have ht := (uniform I).expect_mono (fun i => ih (i::l))
    rw [expect_mul_right,expect_sub,expect_const,expect_mul_left] at ht
    apply le_trans _ (add_le_add ht (le_refl (U l 0)))
    rcases le_or_gt r l.toFinset.card with hl|hl
    · have ha : missing r l = 0 := by simp [missing,Nat.sub_eq_zero_of_le hl]
      have hb (i : I) : missing r (i::l) = 0 := by
        have hx := hl.trans (Finset.card_le_card (Finset.subset_insert i l.toFinset))
        simp [missing,Nat.sub_eq_zero_of_le hx]
      simp only [ha,hb,expect_const]
      linarith [h l hl]
    · linarith only [mul_le_mul_of_nonneg_right (drift hr l hl) hv,h₀ l]

end Pin
end Visibility

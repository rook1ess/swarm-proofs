module
public import Visibility.SeparateFinite

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {I : Type*} [Fintype I] {x w : I → ℝ} {δ ε : ℝ}

def cancelAt (w x : I → ℝ) (a i : I) := w i * (x i - x a)

theorem shifted_moment (w x : I → ℝ) (a : I) (k : ℕ) :
    moment (cancelAt w x a) x k = moment w x (k+1) - x a * moment w x k := by
  rw [moment,moment,moment,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold cancelAt;rw [pow_succ];ring

theorem shifted_bound (hx : ∀ i, |x i| ≤ 1) {n : ℕ}
    (h : ∀ k, k ≤ n+1 → |moment w x k| ≤ ε) (a : I) :
    ∀ k, k ≤ n → |moment (cancelAt w x a) x k| ≤ 2*ε := by
  intro k hk
  rw [shifted_moment,two_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (h _ (by omega))
    ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (h _ (by omega)))

/-- Stability of the mass on one side of a gap. There is no lower bound
on the distance between two atoms on the same side. -/
theorem isolated_mass (hx : ∀ i, |x i| ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (U : Finset I) (sep : ∀ a ∈ U, ∀ b ∉ U, δ ≤ |x a - x b|)
    (n : ℕ) (S : Finset I) (hs : S.card ≤ n)
    (hw : ∀ i ∉ S, w i = 0) (hε : 0 ≤ ε) (h : ∀ k, k ≤ n → |moment w x k| ≤ ε) :
    |∑ i ∈ U, w i| ≤ (4/δ)^n * ε := by
  classical
  induction n generalizing w ε S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz : ∀ i, w i = 0 := fun i => hw i (by simp [he])
    simpa [hz] using hε
  | succ n ih =>
    by_cases ha : ∃ a ∈ S, a ∈ U
    · by_cases hb : ∃ b ∈ S, b ∉ U
      · obtain ⟨a,ha,ha'⟩ := ha
        obtain ⟨b,hb,hb'⟩ := hb
        have hstep (c : I) (hc : c ∈ S) :
            |∑ i ∈ U, cancelAt w x c i| ≤ (4/δ)^n * (2*ε) := by
          apply ih (w := cancelAt w x c) (S := S.erase c) _ _ (by positivity)
            (shifted_bound hx h c)
          · rw [Finset.card_erase_of_mem hc];omega
          · intro i hi
            by_cases e : i = c
            · simp [cancelAt,e]
            · simp [cancelAt,hw i (by simpa [e] using hi)]
        have hm : (∑ i ∈ U, w i)*(x a-x b) =
            (∑ i ∈ U, cancelAt w x b i) - ∑ i ∈ U, cancelAt w x a i := by
          rw [Finset.sum_mul,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by unfold cancelAt;ring
        apply le_of_mul_le_mul_right _ hd
        apply (mul_le_mul_of_nonneg_left (sep a ha' b hb') (abs_nonneg _)).trans
        rw [← abs_mul,hm]
        apply (abs_sub _ _).trans
        apply (add_le_add (hstep b hb) (hstep a ha)).trans_eq
        rw [pow_succ]
        field_simp
        ring
      · have he : ∑ i ∈ U, w i = moment w x 0 := by
          simp only [moment,pow_zero,mul_one]
          exact Finset.sum_subset (Finset.subset_univ U) fun i _ hi =>
            hw i (fun hm => hb ⟨i,hm,hi⟩)
        rw [he]
        apply (h 0 (by omega)).trans
        exact le_mul_of_one_le_left hε (one_le_pow₀ ((one_le_div hd).mpr (by linarith)))
    · rw [Finset.sum_eq_zero (fun i hi => hw i (fun hm => ha ⟨i,hm,hi⟩)),abs_zero]
      positivity

theorem mass_bound (hx : ∀ i, |x i| ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (U : Finset I) (sep : ∀ a ∈ U, ∀ b ∉ U, δ ≤ |x a - x b|)
    (hε : 0 ≤ ε) (h : ∀ k, k ≤ Fintype.card I → |moment w x k| ≤ ε) :
    |∑ i ∈ U, w i| ≤ (4/δ)^Fintype.card I * ε :=
  isolated_mass hx hd hd' U sep _ Finset.univ (by simp) (by simp) hε h

end ScoreTest
end Visibility

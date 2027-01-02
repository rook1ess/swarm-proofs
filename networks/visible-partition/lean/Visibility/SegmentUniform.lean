module
public import Visibility.SegmentEndpoints

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M N : SBM L) (π : Grouping L C) {n : ℕ} {s t r d b : ℝ}

theorem speed_factor (ht : 0 < t) (hr : t < r)
    (hd : 0 < d) (hb : 0 < b) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Drift.factor (speed t r s) d b ≤ Drift.factor ((r-t)/r) d b := by
  have hp := ht.trans hr
  have hq := schedule_pos ht hr hs
  have ha := sub_pos.mpr hr
  have hu : (r-t)/r ≤ speed t r s :=
    div_le_div_of_nonneg_left ha.le hq (schedule_range hr hs).2
  unfold Drift.factor Drift.penalty
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply div_le_div_of_nonneg_left
  · unfold Drift.coef; positivity
  · positivity
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem segment_uniform (h : M.prior = N.prior) (ht : 0 < t) (hr : t < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1, s ∈ Set.Ioo (0:ℝ) 1 ∧
        Pin.KL (M.law n t) (N.law n t) ≤ K *
          (1+(M.segment N hs).pairPower (schedule t r s) n (M.difference N)) := by
  obtain ⟨d₁,b₁,h₁,g₁,w₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,h₂,g₂,w₂⟩ := N.two_sided_bound
  let d := min d₁ d₂
  let b := max b₁ b₂
  have hp := ht.trans hr
  have hd : 0 < d := lt_min h₁ h₂
  have hb : 0 < b := zero_lt_one.trans_le (g₁.trans (le_max_left ..))
  have hw (a j) : M.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_left ..).trans (w₁ a j).1,(w₁ a j).2.trans (le_max_left ..)⟩
  have hu (a j) : N.kernel a j ∈ Set.Icc d b :=
    ⟨(min_le_right ..).trans (w₂ a j).1,(w₂ a j).2.trans (le_max_right ..)⟩
  let B := r*b+1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hB
  let A := Drift.factor ((r-t)/r) (t*d) B
  have hA : 0 < A := Drift.factor_pos (div_pos (sub_pos.mpr hr) hp) (mul_pos ht hd) hb'
  refine ⟨A*(2*r^2 + 8*B^4),by positivity,?_⟩
  filter_upwards [small_eventually zero_lt_one hB] with n hn
  obtain ⟨s,hs,hs',he⟩ := M.segment_compare N h ht hr hw hu hd hn.2
  refine ⟨s,hs,hs',he.trans ?_⟩
  let J := (M.segment N hs).pairPower (schedule t r s) n (M.difference N)
  have hJ : 0 ≤ J := pair_nonneg _ _ _ _
  have hu' : schedule t r s ^ 2 ≤ r^2 :=
    pow_le_pow_left₀ (schedule_pos ht hr hs).le (schedule_range hr hs).2 _
  have hc : 8*B^4*Fintype.card (Edge n)*(1/(n:ℝ))^2 ≤ 8*B^4 := by
    have hn' := hn.1
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (edge_count n) (show 0 ≤ 8*B^4 by positivity))
      (sq_nonneg (1/(n:ℝ)))).trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_right (speed_factor ht hr (mul_pos ht hd) hb' hs)
    (show 0 ≤ 2*(schedule t r s^2 * J)+8*B^4*Fintype.card (Edge n)*(1/(n:ℝ))^2 by positivity)).trans ?_
  rw [mul_assoc A]
  apply mul_le_mul_of_nonneg_left _ hA.le
  change 2*(schedule t r s ^ 2*J) + _ ≤ _ * (1+J)
  nlinarith only [mul_le_mul_of_nonneg_right hu' hJ,hc,sq_nonneg r,
    mul_nonneg (show 0 ≤ B^4 by positivity) hJ]

end SBM
end Visibility

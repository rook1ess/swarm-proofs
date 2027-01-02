module
public import Visibility.PinUpper

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (t : ℝ) (f : L → ℝ)

theorem pinned_nonneg (m n : ℕ) : 0 ≤ M.pinned t f m n := by
  rw [pinned]
  split
  · rename_i hn
    have : NeZero n := ⟨hn.ne'⟩
    let p := uniform (Fin n)
    let V := fun i (x : Labels n L) => x i
    apply expect_nonneg
    intro g
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg fun k _ => ?_
    have h := Pin.step_le p V (show (fun _ => (0:ℝ)) ≤ Pin.advantage p V f from
      Pin.advantage_nonneg p V f) k (M.post t g)
    rw [Pin.step_const] at h
    exact h
  · exact le_rfl

omit [DecidableEq L] in
theorem choose_pins (B ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ B^2 * ((Fintype.card L:ℝ)/Real.sqrt m) < ε := by
  have h := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (Fintype.card L:ℝ)).const_mul (B^2)
  rw [mul_zero] at h
  exact ((eventually_gt_atTop (0:ℕ)).and (h.eventually_lt_const hε)).exists

theorem pin_algorithm {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) :
    ∃ x : Algorithm, ∀ᶠ n in atTop, M.pinned t f m n ≤ (Fintype.card L:ℝ)^m * B * M.gain t f (x n) := by
  choose X h using fun n (hn : 0 < n) => M.remove_pins t f hB hf hm hn
  let x : Algorithm := fun n => if hn : 0 < n then X n hn else fun _ _ => ⟨0,by simp⟩
  refine ⟨x,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa only [x,dite_eq_left hn] using h n hn

/-- Vanishing gain for all graph-only decisions is equivalent to vanishing
posterior energy for every fixed finite pin budget. -/
theorem invisible_pinned :
    M.Invisible t f ↔ ∀ m : ℕ, 0 < m → Tendsto (M.pinned t f m) atTop (𝓝 0) := by
  obtain ⟨B,hB,hf⟩ := bounded f
  constructor
  · intro h m hm
    obtain ⟨x,hx⟩ := M.pin_algorithm t f hm hB hf
    have ht := (h x).const_mul ((Fintype.card L:ℝ)^m * B)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (M.pinned_nonneg _ _ _)) hx
  · intro h x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m,hm,he⟩ := choose_pins (L := L) B (ε^2/2) (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (h m hm).eventually_lt_const (show 0 < ε^2/2 by positivity)] with n hn hp
    rw [Real.dist_eq,sub_zero,← sq_lt_sq₀ (abs_nonneg _) hε.le,sq_abs]
    exact (M.gain_pinned t f hf hm hn (x n)).trans_lt (by linarith)

theorem mean_pinned :
    M.Mean t f ↔ ∃ m : ℕ, 0 < m ∧ ∃ b : ℝ, 0 < b ∧
      ∀ᶠ n in atTop, b ≤ M.pinned t f m n := by
  have : Nonempty L := M.inhabited
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := L))
  obtain ⟨B,hB,hf⟩ := bounded f
  constructor
  · rintro ⟨c,hc,x,hx⟩
    obtain ⟨m,hm,he⟩ := choose_pins (L := L) B (c^2/2) (by positivity)
    refine ⟨m,hm,c^2/2,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),hx] with n hn hx'
    linarith [pow_le_pow_left₀ hc.le hx' 2,M.gain_pinned t f hf hm hn (x n)]
  · rintro ⟨m,hm,b,hb,h⟩
    obtain ⟨x,hx⟩ := M.pin_algorithm t f hm hB hf
    refine ⟨b / ((Fintype.card L:ℝ)^m * B),by positivity,x,?_⟩
    filter_upwards [h,hx] with n hn hx'
    exact (div_le_iff₀' (by positivity)).mpr (hn.trans hx')

theorem pinned_upper {s : ℕ → ℝ} (ht : 0 < t) (hs : Local t s)
    {m : ℕ} (hm : 0 < m) {ε B : ℝ} (hε : 0 < ε) (hf : ∀ a, |f a| ≤ B)
    (h : ∀ᶠ n in atTop, M.pinned (s n) f m n + B^2 * ((Fintype.card L:ℝ) / Real.sqrt m)
      ≤ (ε/2)^2) : limsup (M.opt t f ε) atTop < 1 := by
  have hx : ∀ᶠ n in atTop, M.opt (s n) f ε n ≤ 1/2 := by
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
    let x := M.best (s n) f ε n
    have hsq := (M.gain_pinned (s n) f hf hm hn' x).trans hn
    have ha : |M.gain (s n) f x| ≤ ε/2 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (half_pos hε).le,sq_abs]
      exact hsq
    have hw := (M.wins_gain (s n) f ε x).trans ((le_abs_self _).trans ha)
    change M.wins (s n) f ε x ≤ _
    apply (mul_le_mul_iff_right₀ hε).mp
    linarith
  obtain ⟨c,hc,hc'⟩ := M.local_upper f ht hs (by norm_num : (1:ℝ)/2 < 1) hx
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le _ (M.opt_nonneg t f ε)) hc').trans_lt hc

theorem pinned_lower {s : ℕ → ℝ} (ht : 0 < t) (hs : Local t s)
    {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n in atTop, b ≤ M.pinned (s n) f m n) : M.Mean t f := by
  have : Nonempty L := M.inhabited
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := L))
  obtain ⟨B,hB,hf⟩ := bounded f
  have hd : 0 < (Fintype.card L:ℝ)^m * B := by positivity
  apply M.lower_of_overlap f ht hs (sq_pos_of_pos (div_pos hb hd))
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨x,hx⟩ := M.remove_pins (s n) f hB hf hm hn'
  exact (pow_le_pow_left₀ (div_pos hb hd).le ((div_le_iff₀' hd).mpr (hn.trans hx)) 2).trans
    (M.gain_replica _ _ x)

end SBM
end Visibility

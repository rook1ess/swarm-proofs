module

public import Astra.Compensated

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (B : Signal X U) {R : Signal X Y} {N : Signal X Z} (p : FiniteLaw X)

omit [Fintype X] in
theorem garbled_batch (hg : Garbled R.send N.send) (k : ℕ) :
    Garbled (R.copies k).send (N.copies k).send := by
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨fun z => pi fun i => Q (z i),fun x => ext_weight fun y => ?_⟩
  rw [copies_send,copies_send,hQ]
  change ∏ i, (N.send x).expect (fun z => (Q z).weight (y i)) =
    (pi fun _ : Fin k => N.send x).expect (fun z => ∏ i, (Q (z i)).weight (y i))
  exact (expect_pi_product _ (fun i z => (Q z).weight (y i))).symm

theorem fine_observation (hg : Garbled R.send N.send)
    (F : FiniteLaw X → ℝ) (G : Y → ℝ) (H : X → Y → ℝ)
    (h : ∀ q : FiniteLaw X, ∀ y : Y, F q ≤ G y+q.expect (fun x => H x y)) :
    p.after N.send F ≤ (p.output R.send).expect G + p.expect (fun x => (R.send x).expect (H x)) := by
  obtain ⟨Q,hQ⟩ := hg
  rw [output_expect,← expect_add]
  have he (x) : (R.send x).expect G + (R.send x).expect (H x) =
      (N.send x).expect (fun z => (Q z).expect fun y => G y + H x y) := by
    rw [hQ,output_expect,output_expect]
    simp only [expect_add]
  simp_rw [he]
  rw [← p.disintegrate N.send (fun x z => (Q z).expect fun y => G y + H x y)]
  apply expect_mono
  intro z
  rw [swap_expect]
  apply le_trans (le_of_eq ((Q z).expect_const _).symm)
  apply expect_mono
  intro y
  rw [expect_add,expect_const]
  exact h _ _

theorem lower_tail (hg : Garbled R.send N.send) {v : ℝ}
    (hv : ∀ r x, (R.send x).covariance (R.logMix r) (R.logMix r) ≤ v)
    (k : ℕ) (c : ℝ) :
    p.after (N.copies k).send (fun q => (max (c-k*R.cost q) 0)^2) ≤
      ((p.output (R.copies k).send).expect (fun y => 2*(c-(R.copies k).logMix p y)^2)) +
        2*(k*v) := by
  let H x y := 2*(R.residual k p x y)^2
  apply le_trans (fine_observation p (garbled_batch hg k) _
    (fun y => 2*(c-(R.copies k).logMix p y)^2) H ?_)
  · apply add_le_add le_rfl
    apply le_trans _ ((p.expect_const _).le)
    apply p.expect_mono
    intro x
    unfold H
    rw [expect_mul_left]
    exact mul_le_mul_of_nonneg_left (R.residual_bound p hv k x) (by norm_num)
  intro q y
  have he := R.residual_score p k q y
  have hh := q.sq_expect_le_expect_sq (fun x => R.residual k p x y)
  unfold H
  rw [expect_mul_left]
  let d := (R.copies k).logMix p y
  let a := q.expect (fun x => R.residual k p x y)
  apply (show (max (c-k*R.cost q) 0)^2 ≤ (c-d+a)^2 from ?_).trans
  · unfold d a
    nlinarith only [hh,sq_nonneg (c - (R.copies k).logMix p y -
      q.expect (fun x => R.residual k p x y))]
  · rcases le_total 0 (c-k*R.cost q) with h|h
    · rw [max_eq_left h]; exact pow_le_pow_left₀ h (by unfold d a; linarith only [he]) _
    · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

end Astra.Signal

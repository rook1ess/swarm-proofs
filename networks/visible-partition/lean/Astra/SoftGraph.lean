module

public import Astra.FlipSensitivity

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Signal Direction Binary

variable {L Z : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Z] (S : Sym L)
  {n : ℕ} [NeZero n] {t : ℝ} (s : Small (t/n) S.upper)
  (R : Signal (Labels n L) Z) (p : FiniteLaw (Labels n L))

def edgeVar (t : ℝ) := 2*t*S.upper*(8/S.lower)^2

theorem flip_variance (x : Labels n L) (z : Z) :
    let K := S.graphSignal s
    (K.send x).covariance (K.deltaLog R p z) (K.deltaLog R p z) ≤
      n*S.edgeVar t*(K.send x).expect (fun g => S.model.drift (K.revise p g)
        (R.revise (K.revise p g) z)) := by
  intro K
  let a := (8/S.lower)^2
  let D (g : Graph n) (e : Edge n) := a*
    (((R.revise (K.revise p g) z).expect fun v => S.model.weights n v e) -
      ((K.revise p g).expect fun v => S.model.weights n v e))^2
  let q (e : Edge n) := (t/n)*S.model.weights n x e
  have hq (e) : q e ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self (valid s (S.bounded n) x e)
  have hs : K.send x = pi (fun e => coin (q e)) := by
    unfold K graphSignal
    rw [signal_send]; rfl
  rw [hs]
  have ht := s.pos
  have hh := s.hpos
  have hm e : q e ≤ t/n*S.upper := mul_le_mul_of_nonneg_left (S.bounded n x e).2 ht.le
  apply (variance_rare q hq hm _ D (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (S.flip_delta s R p z)).trans
  rw [← expect_mul_left,← expect_mul_left]
  apply expect_mono
  intro g
  unfold D
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (S.model.drift_edges (K.revise p g) (R.revise (K.revise p g) z))
    (show 0 ≤ a from sq_nonneg _)) (by positivity)).trans_eq
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold edgeVar a
  field_simp

theorem sensitivity_graph :
    (S.graphSignal s).sensitivity R p ≤
    n*S.edgeVar t*(24*S.shiftCost)*p.after (S.graphSignal s).send (fun q => S.rise q R.send) := by
  let K := S.graphSignal s
  let F q (x : Labels n L) := (R.send x).expect fun z => S.model.drift q (R.revise q z)
  have he : p.after K.send (fun q => q.after R.send (S.model.drift q)) =
      p.expect (fun x => (R.send x).expect fun z => (K.send x).expect fun g =>
        S.model.drift (K.revise p g) (R.revise (K.revise p g) z)) := by
    have hi (q : FiniteLaw (Labels n L)) : q.after R.send (S.model.drift q) = q.expect (F q) := by
      rw [← R.revise_after,output_expect]
    simp_rw [hi]
    rw [K.revise_disint p F]
    exact p.expect_congr fun x => swap_expect _ _ _
  apply (p.expect_mono fun x => (R.send x).expect_mono (S.flip_variance s R p x)).trans
  simp only [expect_mul_left]
  rw [← he,mul_assoc _ (24*S.shiftCost),← after_mul p _ _ (24*S.shiftCost)]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : 0 < t := (div_pos_iff_of_pos_right hn).mp s.pos
  have hh := s.hpos
  exact mul_le_mul_of_nonneg_left (p.after_mono K.send (fun r => S.drift_gain r R.send))
    (show 0 ≤ (n:ℝ)*S.edgeVar t by unfold edgeVar; positivity)

theorem soft_graph :
    (noisy S n).Soft (S.graphSignal s) R (n*S.edgeVar t*(24*S.shiftCost)) := by
  intro q
  apply (q.after_mono _ (S.sensitivity_graph s R)).trans
  rw [after_mul,after_comm]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : 0 < t := (div_pos_iff_of_pos_right hn).mp s.pos
  have hh := s.hpos
  have hc := S.shiftCost_pos
  apply mul_le_mul_of_nonneg_left _ (by unfold edgeVar; positivity)
  apply q.after_mono
  intro r
  unfold rise Signal.span
  rw [after_sub]
  exact sub_le_sub le_rfl ((noisy S n).cost_mono _ _)

end Astra.Sym

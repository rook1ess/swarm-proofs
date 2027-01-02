module

public import Astra.RejectBound

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Filter Topology

variable {L : Type} [Fintype L] {T : Msg L → Msg L}
    {δ A r b M : ℝ} {a : L → ℝ} {D : Evaluator L}

theorem SampleBound.nonneg (h0 : SampleBound D A b) : 0 ≤ A := by
  have hz := h0 0 _ (.zero 0 (by norm_num))
  rw [pow_zero,mul_one] at hz; exact (abs_nonneg _).trans hz

theorem PrefixBound.mono {C : ℝ} (hp : PrefixBound D T M b r) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (h : M ≤ C) : PrefixBound D T C b r := fun {_} _ {_ _ _} hP f hf =>
  (hp hP f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity)) (by positivity))

theorem Accept.estimate (h : Accept T δ a) (hd : LinearEval D) (hm : BoundedEval D M)
    (hb : 1 ≤ b) (hr : 1 ≤ r) (hc : retryFactor δ b r < 1) (h0 : SampleBound D A b) :
    PrefixBound D T A b r := by
  let c := retryFactor δ b r
  have hcp : 0 < c := retry_pos h.range hb hr
  have ha := h0.nonneg
  have hm0 : 0 ≤ M := (abs_nonneg _).trans
    (hm (fun _ => 0) continuous_const (by intro; norm_num))
  have hi (n : ℕ) : PrefixBound D T (A+M*c^n) b r := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact PrefixBound.mono (hm.prefix h.cont hm0 hb hr) hb hr (le_add_of_nonneg_left ha)
    | succ n ih =>
      apply h.improve hd hb hr ih h0 (le_add_of_nonneg_right (by positivity))
      change (A+M*c^n)*c ≤ _
      rw [pow_succ,add_mul,← mul_assoc]
      exact add_le_add (mul_le_of_le_one_right ha hc.le) le_rfl
  intro I _ j k P hp f hf
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hcp.le hc).const_mul M).const_add A).mul_const
    (b^j)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (A+M*c^n)*b^j*r^k) atTop (𝓝 (A*b^j*r^k)) from
      by simpa only [mul_zero,add_zero] using! ht.mul_const (r^k))
  exact Eventually.of_forall fun n => hi n hp f hf

namespace Sym
variable [Nontrivial L] (S : Sym L)

theorem accept_link (x : Msg L) :
    Accept (fun u => S.revise u x) S.share (fun i => S.row i x / S.upper) := by
  have hh := one_pos.trans_le S.upper_ge
  refine ⟨S.share_range,S.revise_cont.comp (continuous_id.prodMk continuous_const),?_,?_⟩
  · intro i
    exact ⟨div_le_div_of_nonneg_right (S.row_lower _ _) hh.le,(div_le_one hh).mpr
      (S.row_upper _ _)⟩
  intro u g
  have he : u.dist.expect (fun i => S.row i x/S.upper) = S.link u x/S.upper := by
    rw [expect_div,link_rows]; rfl
  rw [he,expect,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u.val i*(S.row i x/S.upper*g i) =
    S.link u x/S.upper*((u.val i*S.row i x/S.link u x)*g i)
  have := S.link_pos u x
  field_simp

theorem upgrade (hd : LinearEval D) (hm : BoundedEval D M)
    (hb : 1 ≤ b) (hr : 1 ≤ r) (hc : retryFactor S.share b r < 1)
    (h0 : SampleBound D A b) : S.TestedBound D (S.upper*(A*b)) r := by
  intro x k f hf
  have hh := one_pos.trans_le S.upper_ge
  let a i := S.row i x/S.upper
  let F i u := a i*f u
  have ha := S.accept_link x
  have hF (i) : SampleTest k (F i) := hf.scale
    ⟨S.share_range.1.le.trans (ha.rates i).1,(ha.rates i).2⟩
  have hp : Prefix 1 (fun u : Msg L => u.dist) := by
    intro j g hg
    exact .step g hg
  have he u : S.weightTest x f u = S.upper*u.dist.expect (fun i => F i (S.revise u x)) := by
    unfold weightTest F a
    rw [expect_mul_right,expect_div,← mul_assoc,mul_div_cancel₀ _ hh.ne',link_rows]
    rfl
  unfold weighted
  rw [funext he,hd.scale (hp.eval_cont ha.cont hF),abs_mul,abs_of_pos hh, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  simpa only [pow_one] using! ha.estimate hd hm hb hr hc h0 hp F hF

end Sym
end Astra

module

public import Astra.FiniteLayers

@[expose] public section
noncomputable section
namespace Astra.Sym
open Supply

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M a b r e t : ℝ} {μ ν : Law L} {K : Law L → Law L} {A : Supply L}

/-- A bound on the discrepancy between the difference and its two BP outputs. -/
def GapError (M : ℝ) (K : Law L → Law L) (μ ν : Law L) (e : ℝ) :=
  S.TestedBound (S.remainderEval (gapEval μ ν) M (K μ) (K ν)) e S.testBase

omit [DecidableEq L] in
theorem two_tilts (he : S.TestedBound (S.readError M K μ) a S.testBase)
    (hg : S.TestedBound (S.readError M K ν) b S.testBase) : S.GapError M K μ ν (a+b) := by
  intro x k f hf
  have hh : S.remainderEval (gapEval μ ν) M (K μ) (K ν) =
      fun g => S.readError M K μ g-S.readError M K ν g := by
    ext g
    exact sub_sub_sub_comm _ _ _ _
  rw [hh,weighted,add_mul]
  exact (abs_sub _ _).trans (add_le_add (he x k f hf) (hg x k f hf))

theorem step_gain (h : Fits M t A) (hr : 1 < r)
    (hb : S.TestedBound (gapEval μ ν) b r) :
    S.TestedBound (S.readGap M (raw h μ) (raw h ν))
      (S.readFactor M*(t/M*b)) (S.share+(1-S.share)*r) := by
  have hx := (TestedBound.raw S hb).nonneg
  have hp := h.time
  have hm := h.pos
  apply S.read_contract h.pos.le (by positivity) hr
  intro x k f hf
  have he := congrArg abs (raw_difference h μ ν (S.weight_cont x hf.cont))
  rw [abs_mul,abs_of_pos h.pos,abs_mul,abs_of_nonneg h.time] at he
  apply le_of_mul_le_mul_left _ h.pos
  rw [weighted,he,← mul_assoc M,← mul_assoc M,mul_div_cancel₀ _ h.pos.ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x k f hf) h.time

def rateCost (M : ℝ) (j : ℕ) :=
  (1+S.readFactor M)^j*(S.upper*S.testBase)

omit [DecidableEq L] in
theorem rateCost_ge (hM : 0 ≤ M) (j : ℕ) : 1 ≤ S.rateCost M j :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (S.readFactor_nonneg hM)))
    (one_le_mul_of_one_le_of_one_le S.upper_ge S.base_gt.le)

theorem up_to (hM : 0 ≤ M) (hk : CommonInput K) (he : S.GapError M K μ ν e)
    (hu : e ≤ a) (hd : SampleBound (gapEval μ ν) a S.testBase) (j : ℕ)
    (hj : ∀ i ≤ j, S.testBase ≤ S.exponent i) :
    S.TestedBound (gapEval μ ν) (S.rateCost M j*a) (S.exponent j) := by
  have ha := hd.nonneg
  induction j with
  | zero =>
    obtain ⟨N,hN⟩ := (limited_gap μ ν).2
    have hi := S.upgrade (linear_gap μ ν) hN S.base_gt.le (by norm_num) S.base_retry hd
    rw [exponent,pow_zero,one_mul,add_sub_cancel]
    exact TestedBound.weaken S hi (by apply le_of_eq; unfold rateCost; ring)
      (by norm_num) le_rfl
  | succ j ih =>
    have hh := ih (fun i h => hj i (by omega))
    have hp := one_pos.trans_le (S.rateCost_ge hM j)
    have hr := S.base_gt.trans_le (hj j (by omega))
    have hv := S.read_contract hM (mul_nonneg hp.le ha) hr (TestedBound.on_gap S hh hk)
    have hc := add_nonneg S.share_range.1.le (mul_nonneg (sub_nonneg.mpr S.share_range.2.le)
      (one_pos.trans hr).le)
    have hz := TestedBound.weaken S hv le_rfl hc (S.exponent_step j)
    have hb := TestedBound.weaken S he (hu.trans (le_mul_of_one_le_left ha (S.rateCost_ge hM j)))
      (one_pos.trans S.base_gt).le (hj _ le_rfl)
    intro x k f hf
    have hx := abs_sub_le (gapEval μ ν (S.weightTest x f))
      (S.readGap M (K μ) (K ν) (S.weightTest x f)) 0
    rw [sub_zero,sub_zero] at hx
    apply hx.trans
    apply (add_le_add (hb x k f hf) (hz x k f hf)).trans_eq
    unfold rateCost readFactor
    rw [pow_succ (1+_)]
    ring

end Astra.Sym

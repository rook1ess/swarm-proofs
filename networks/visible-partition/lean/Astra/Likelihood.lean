module

public import Astra.ProductChange
public import Astra.Below

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Function Binary

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n] {t : ℝ}

def lower := 1-S.r
def width := 2/S.lower + 2*S.upper

omit [DecidableEq L] [Nontrivial L] in
theorem lower_pos : 0 < S.lower := sub_pos.mpr S.hr.2

omit [DecidableEq L] in
theorem width_pos : 0 < S.width := by
  have := S.lower_pos
  have hu : 0 < S.upper := zero_lt_one.trans_le S.upper_ge
  unfold width
  positivity

def Z (t : ℝ) (g : Graph n) :=
  (S.model.law n t).weight g / nullMass (Edge n) (t/n) g

def logZ (t : ℝ) (g : Graph n) := Real.log (S.Z t g)

omit [NeZero n] in
theorem law_eq (n : ℕ) (t : ℝ) :
    S.model.law n t = obsLaw (S.model.iid n) (S.model.weights n) (t/n) := by
  rw [Model.law,Model.channel_eq]
  rfl

omit [NeZero n] in
theorem law_pos (s : Small (t/n) S.upper) (g : Graph n) : 0 < (S.model.law n t).weight g := by
  rw [S.law_eq]
  exact mass_pos _ (valid s (S.bounded n)) _

omit [NeZero n] in
theorem Z_pos (s : Small (t/n) S.upper) (g : Graph n) : 0 < S.Z t g :=
  div_pos (S.law_pos s g) (null_pos s.domain g)

omit [NeZero n] in
theorem flip_logZ (s : Small (t/n) S.upper) (g : Graph n) (i : Edge n) (hi : g i = false) :
    S.logZ t (toggle i g) - S.logZ t g =
      Real.log (predict (S.model.iid n) (S.model.weights n) (t/n) g i) := by
  rw [logZ, logZ, ← Real.log_div (S.Z_pos s _).ne' (S.Z_pos s _).ne']
  congr 1
  let m := S.model.iid n
  let w := S.model.weights n
  have hw := valid s (S.bounded n)
  unfold Z
  rw [S.law_eq]
  change mass m w (t/n) (toggle i g) / nullMass (Edge n) (t/n) (toggle i g) /
    (mass m w (t/n) g / nullMass (Edge n) (t/n) g) = _
  rw [mass_odds m s.domain hw _ _ hi, null_odds s.domain g i hi]
  have hp : 0 < mass m w (t/n) g := mass_pos _ hw g
  have hq := null_pos s.domain g
  have hv := s.pos
  have hu := sub_pos.mpr s.domain.2
  unfold w at *
  generalize t / (n : ℝ) = v at *
  field_simp
  rfl

omit [NeZero n] in
theorem predict_bounds (s : Small (t/n) S.upper) (g : Graph n) (i : Edge n) :
    predict (S.model.iid n) (S.model.weights n) (t/n) g i ∈
      Set.Icc (S.lower/2) (2*S.upper) := by
  let p := Binary.post (S.model.iid n) (S.model.weights n) (t/n) g
  refine ⟨?_,(mean_odds p (fun x => S.model.weights n x i) s (fun x => S.bounded n x i)).2⟩
  apply (p.expect_const (S.lower/2)).symm.trans_le
  apply expect_mono
  intro x
  let z := S.model.weights n x i
  have h := S.bounded n x i
  have h₀ : S.lower ≤ z := by
    unfold lower
    change _ ≤ 1+S.r*C _ _
    nlinarith [mul_le_mul_of_nonneg_left (C_min (x i.val.1) (x i.val.2)) S.hr.1.le]
  have hz : 0 < z := h.1
  have hd : 0 < 1 - (t/n)*z := by linarith [s.bound (show z ≤ S.upper from h.2)]
  change S.lower/2 ≤ oddsRatio (t/n) z
  rw [oddsRatio, le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right s.half hz.le,
    mul_nonneg S.lower_pos.le (mul_pos s.pos hz).le]

omit [DecidableEq L] in
theorem log_bound {z : ℝ} (h : z ∈ Set.Icc (S.lower/2) (2*S.upper)) :
    |Real.log z| ≤ S.width := by
  have hl := S.lower_pos
  have hz : 0 < z := lt_of_lt_of_le (by positivity) h.1
  have hi : z⁻¹ ≤ 2/S.lower := by
    rw [inv_eq_one_div, div_le_div_iff₀ hz hl]
    linarith [h.1]
  unfold width
  exact abs_le.mpr ⟨by linarith [S.upper_ge, Real.one_sub_inv_le_log_of_pos hz],
    by linarith [h.2, Real.log_le_sub_one_of_pos hz, show 0 < 2/S.lower by positivity]⟩

omit [NeZero n] in
theorem logZ_osc (s : Small (t/n) S.upper) : Osc (S.logZ (n := n) t) (fun _ => S.width) := by
  intro g i a b
  have he := S.flip_logZ s (update g i false) i (update_self _ _ _)
  have hl := S.log_bound (S.predict_bounds s (update g i false) i)
  rw [← he] at hl
  simp only [toggle,update_self, Bool.not_false,update_idem] at hl
  cases a <;> cases b
  · simpa using S.width_pos.le
  · rw [abs_sub_comm]; exact hl
  · exact hl
  · simpa using S.width_pos.le

theorem logZ_expect (s : Small (t/n) S.upper) :
    (S.model.joint n t).expect (fun z => S.logZ t z.2) = (n : ℝ)*S.D n t := by
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [D, Model.entropy_formula _ _ t (null_pos s.domain), mul_div_cancel₀ _ hp,
    Model.joint, expect_bind, Model.law, output_expect]
  rfl

def varianceConst (t : ℝ) := t*S.upper*S.width^2+(t*S.upper*S.width)^2

theorem logZ_variance (s : Small (t/n) S.upper) :
    (S.model.joint n t).expect (fun z => (S.logZ t z.2 - (n : ℝ)*S.D n t)^2) ≤
      (n : ℝ)*S.varianceConst t := by
  have h := S.joint_variance s S.width_pos.le (S.logZ_osc s)
  rw [covariance_centered, S.logZ_expect s] at h
  simpa only [sq, varianceConst] using h

end Astra.Sym

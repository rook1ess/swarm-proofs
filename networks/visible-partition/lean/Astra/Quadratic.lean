module

public import Astra.Experiment

@[expose] public section
noncomputable section
namespace Astra

theorem Λ_upper {z : ℝ} (hz : 0 < z) : Λ z ≤ (z-1)^2 := by
  unfold Λ
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hz.le]

theorem Λ_sqrt {z : ℝ} (hz : 0 < z) : (Real.sqrt z - 1)^2 ≤ Λ z := by
  have hs := Real.sqrt_pos.mpr hz
  have he : Real.log z = 2 * Real.log (Real.sqrt z) := by
    simpa [Real.sq_sqrt hz.le] using Real.log_pow (Real.sqrt z) 2
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hs) hz.le
  have hm : z * (Real.sqrt z)⁻¹ = Real.sqrt z := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← sq, Real.sq_sqrt hz.le]
  rw [mul_sub, mul_one, hm] at h
  rw [Λ, he]
  nlinarith [Real.sq_sqrt hz.le]

theorem Λ_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Λ z :=
  (sq_nonneg _).trans (Λ_sqrt hz)

theorem Λ_lower {z h : ℝ} (hz : 0 < z) (hu : z ≤ 2*h) :
    (z-1)^2 ≤ (4*h+2) * Λ z := by
  have h1 : (Real.sqrt z + 1)^2 ≤ 4*h+2 := by
    nlinarith [Real.sq_sqrt hz.le, sq_nonneg (Real.sqrt z - 1)]
  have h2 : z-1 = (Real.sqrt z + 1)*(Real.sqrt z - 1) := by
    nlinarith [Real.sq_sqrt hz.le]
  rw [h2, mul_pow]
  exact mul_le_mul h1 (Λ_sqrt hz) (sq_nonneg _) ((sq_nonneg _).trans h1)

namespace Binary
open FiniteLaw
variable {t z h : ℝ}

structure Small (t h : ℝ) : Prop where
  pos : 0 < t
  top : 1 ≤ h
  sparse : t*h ≤ 1/2

theorem Small.hpos (s : Small t h) : 0 < h := zero_lt_one.trans_le s.top

theorem Small.half (s : Small t h) : t ≤ 1/2 := by
  nlinarith [s.pos, s.top, s.sparse]

theorem Small.domain (s : Small t h) : t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨s.pos, by linarith [s.half]⟩

theorem Small.reduce (s : Small t h) {u : ℝ} (hu : 0 < u) (ht : u ≤ t) : Small u h :=
  ⟨hu,s.top,(mul_le_mul_of_nonneg_right ht s.hpos.le).trans s.sparse⟩

theorem Small.bound (s : Small t h) (hz : z ≤ h) : t*z ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left hz s.pos.le).trans s.sparse

theorem odds_bounds (s : Small t h) (hz : 0 < z) (hu : z ≤ h) :
    oddsRatio t z ∈ Set.Ioc (0 : ℝ) (2*h) := by
  have hd : 0 < 1-t*z := by linarith [s.bound hu]
  refine ⟨div_pos (mul_pos (sub_pos.mpr s.domain.2) hz) hd, (div_le_iff₀ hd).mpr ?_⟩
  nlinarith [mul_pos s.pos hz, mul_le_mul_of_nonneg_left (s.bound hu) s.hpos.le]

theorem odds_bias (s : Small t h) (hz : 0 < z) (hu : z ≤ h) :
    |oddsRatio t z - z| ≤ 2*t*h^2 := by
  have hd : 0 < 1-t*z := by linarith [s.bound hu]
  have he : oddsRatio t z - z = t*z*(z-1)/(1-t*z) := by
    unfold oddsRatio; field_simp; ring
  rw [he, abs_div, abs_of_pos hd, abs_mul, abs_of_pos (mul_pos s.pos hz), div_le_iff₀ hd]
  have hb : |z-1| ≤ h := abs_le.mpr ⟨by linarith [s.top], by linarith⟩
  calc
    _ ≤ t*h*h := by have := s.pos; have := s.hpos; gcongr
    _ = 2*t*h^2 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [s.bound hu]) (by have := s.pos; positivity)

theorem odds_error (s : Small t h) {u v : ℝ} (hb : |u-v| ≤ 2*t*h^2) :
    u^2 ≤ 2*v^2 + 8*t*h^4 := by
  have hh := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have hs : t^2 ≤ t := by nlinarith [s.pos, s.half]
  nlinarith [sq_nonneg (u-2*v), mul_le_mul_of_nonneg_right hs (show 0 ≤ h^4 by positivity)]

variable {X : Type*} [Fintype X] (p : FiniteLaw X) (w : X → ℝ)

theorem mean_odds (s : Small t h) (hw : ∀ x, w x ∈ Set.Ioc (0 : ℝ) h) :
    p.expect (fun x => oddsRatio t (w x)) ∈ Set.Ioc (0 : ℝ) (2*h) :=
  ⟨p.expect_pos (fun x => (odds_bounds s (hw x).1 (hw x).2).1),
    (p.expect_mono (fun x => (odds_bounds s (hw x).1 (hw x).2).2)).trans_eq (p.expect_const _)⟩

theorem mean_bias (s : Small t h) (hw : ∀ x, w x ∈ Set.Ioc (0 : ℝ) h) :
    |(p.expect (fun x => oddsRatio t (w x)) - 1) - p.expect (fun x => w x-1)| ≤
      2*t*h^2 := by
  have hb := p.abs_expect_le (fun x => odds_bias s (hw x).1 (hw x).2)
  simpa only [expect_sub, expect_const, sub_sub_sub_cancel_right] using hb

theorem absent_lower (s : Small t h) (hw : ∀ x, w x ∈ Set.Ioc (0 : ℝ) h) :
    p.expect (fun x => w x-1)^2 ≤
      (8*h+4) * (Λ (p.expect (fun x => oddsRatio t (w x))) / (1-t)) + 8*t*h^4 := by
  have hz := mean_odds p w s hw
  have hb := mean_bias p w s hw
  rw [abs_sub_comm] at hb
  apply (odds_error s hb).trans
  apply add_le_add _ le_rfl
  have hd := sub_pos.mpr s.domain.2
  have hu := Λ_lower hz.1 hz.2
  have hq := Λ_nonneg hz.1
  have ht := s.pos
  have hh := s.hpos
  rw [← mul_div_assoc, le_div_iff₀ hd]
  nlinarith [mul_nonneg ht.le (sq_nonneg (p.expect (fun x => oddsRatio t (w x)) - 1))]

theorem absent_upper (s : Small t h) (hw : ∀ x, w x ∈ Set.Ioc (0 : ℝ) h) :
    Λ (p.expect (fun x => oddsRatio t (w x))) / (1-t) ≤
      4*p.expect (fun x => w x-1)^2 + 16*t*h^4 := by
  have hz := mean_odds p w s hw
  have hb := odds_error s (mean_bias p w s hw)
  have hd := sub_pos.mpr s.domain.2
  have hu := (Λ_upper hz.1).trans hb
  rw [div_le_iff₀ hd]
  have hh : 0 ≤ 4*p.expect (fun x => w x-1)^2 + 16*t*h^4 := by have := s.pos; positivity
  linarith [mul_le_mul_of_nonneg_left s.half hh]

end Binary
end Astra

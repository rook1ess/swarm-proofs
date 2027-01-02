module

public import Astra.Barrier

@[expose] public section
noncomputable section
namespace Astra.Comp
open Filter Topology

def wall (β δ t x : ℝ) := β * (2*t+x)^2 + 8*δ*t

theorem wall_move {β δ t x u : ℝ} (hb : 0 ≤ β) (hx : 0 ≤ x) (hu : u ∈ Set.Ico 0 t) :
    (t-u) * (2*β*(2*t+x) + 8*δ) ≤ wall β δ t x - wall β δ u x := by
  have he : 0 ≤ (t-u)*β*(4*u+2*x) := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le) hb)
    (by linarith [hu.1])
  unfold wall
  linarith

theorem wall_size (β δ t x : ℝ) (n : ℕ) [NeZero n] :
    n*(wall β δ t (x+unitRate n) - wall β δ t x) =
      2*β*(2*t+x) + β*unitRate n := by
  have hn := zero_lt_one.trans_le (real_size n)
  unfold unitRate wall
  field_simp; ring

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
  {S : Sym L} {n m : ℕ} [NeZero n] [NeZero m]
  {t T β δ R σ : ℝ}

namespace Side

def objective (a : Side) (m : ℕ) [NeZero m] (β δ : ℝ)
    (x : State S n) (j : ℕ) (t : ℝ) :=
  a.raw x t j - a.flip.smooth m x t j - wall β δ t x.mass - penalty S.markBound m j/n

variable (a : Side) (x : State S n) {j : ℕ}

theorem obj_cont (hr : S.regular n T) (j : ℕ) :
    ContinuousOn (a.objective m β δ x j) (Set.Icc 0 T) :=
  (((a.raw_cont x hr j).sub (a.flip.smooth_cont x hr j)).sub
    (show ContinuousOn (fun t => wall β δ t x.mass) _ by unfold wall; fun_prop)).sub continuousOn_const

theorem obj_scale (j : ℕ) :
    n * a.objective m β δ x j t =
      (n*a.raw x t j - rival m S.markBound (fun i => n*a.flip.raw x t i) j) -
      n*wall β δ t x.mass := by
  have hn := zero_lt_one.trans_le (real_size n)
  rw [rival,← a.flip.smooth_scaled,objective]
  field_simp; ring

theorem obj_outside (ht : 0 ≤ t) (hr : S.regular n t) (hj : 6*m ≤ j) :
    a.objective m β δ x j t ≤ a.objective m β δ x 0 t := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (real_size n))
  rw [obj_scale,obj_scale]
  exact sub_le_sub (rival_outside (a.increments x ht hr) (a.flip.increments x ht hr)
    S.markBound_pos.le hj) le_rfl

theorem obj_cap (hb : 0 ≤ β) (hd : 0 ≤ δ) (ht : 0 ≤ t) (hr : S.regular n t)
    (hx : x.mass ≤ R) (hj : j ≤ 6*m) (hm : m ≤ n)
    (he : (R+6)*unitRate n*S.markBound ≤ δ) :
    a.objective m β δ x j t ≤ δ + 4*t*S.markBound - β*x.mass^2 := by
  have hn := zero_lt_one.trans_le (real_size n)
  have hz : j*unitRate n ≤ 6 := by
    rw [unitRate,← mul_div_assoc,mul_one,div_le_iff₀ hn]
    exact_mod_cast show j ≤ 6*n by omega
  have hi := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hx hz) (unitRate_pos n).le) S.markBound_pos.le).trans he
  have h₁ := mul_le_mul_of_nonneg_left (show x.mass^2 ≤ (2*t+x.mass)^2 from
    pow_le_pow_left₀ x.mass_pos (by linarith) _) hb
  have h₂ := div_nonneg (penalty_nonneg S.markBound_pos.le m j) hn.le
  unfold objective wall
  linarith [a.global_cap (m := m) x ht hr j,mul_nonneg hd ht]

theorem at_noise (ht : 0 ≤ t) (hr : S.regular n t)
    (h : ∀ i, i ≤ 6*m → a.objective m β δ x i t ≤ a.objective m β δ x j t + unitRate n^2) :
    ∀ i, n*a.raw x t i - rival m S.markBound (fun l => n*a.flip.raw x t l) i ≤
      n*a.raw x t j - rival m S.markBound (fun l => n*a.flip.raw x t l) j + unitRate n := by
  intro i
  have he : a.objective m β δ x i t ≤ a.objective m β δ x j t + unitRate n^2 := by
    rcases le_total i (6*m) with hi|hi
    · exact h _ hi
    exact (a.obj_outside x ht hr hi).trans (h 0 (Nat.zero_le _))
  have hn := zero_lt_one.trans_le (real_size n)
  have hh := mul_le_mul_of_nonneg_left he hn.le
  rw [mul_add,obj_scale,obj_scale,show n*unitRate n^2 = unitRate n by unfold unitRate; field_simp] at hh
  linarith

end Side
end Astra.Comp

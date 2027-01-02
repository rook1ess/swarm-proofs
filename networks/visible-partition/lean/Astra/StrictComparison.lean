module

public import Astra.EffectiveBracket

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw Filter

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def lowerEnd (S : Sym L) (N : ℕ) := S.bracketLo N (sample S N)
def upperEnd (S : Sym L) (N : ℕ) := S.bracketHi N (sample S N)

/-- Eventual strict separation, with no decision procedure assumed at equality. -/
theorem strict_comparison (S : Sym L) (hq : 5 ≤ Fintype.card L) (t : ℝ)
    (hne : t ≠ S.threshold) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (t < S.threshold ↔ t < lowerEnd S N) ∧ (S.threshold < t ↔ upperEnd S N < t) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hr := sq_pos_of_pos S.hr.1
  have hl := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [Filter.eventually_ge_atTop 2,
    hl.eventually (Filter.eventually_gt_atTop (2/(|t-S.threshold| * S.r^2)))] with N hn hv
  have ha : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : 2/(N*S.r^2) < |t-S.threshold| := by
    rw [div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ (mul_pos hp hr)).mp hv).trans_eq (by ring)
  obtain ⟨⟨h₁,h₂⟩,hb⟩ := finite_bracket S hq hn
  have he : upperEnd S N-lowerEnd S N < |t-S.threshold| := hb.trans_lt hh
  change lowerEnd S N ≤ S.threshold at h₁
  change S.threshold ≤ upperEnd S N at h₂
  refine ⟨⟨fun hu => ?_,fun hu => hu.trans_le h₁⟩,⟨fun hu => ?_,fun hu => h₂.trans_lt hu⟩⟩
  · rw [abs_of_neg (sub_neg.mpr hu)] at he
    linarith
  rw [abs_of_pos (sub_pos.mpr hu)] at he
  linarith

end Astra.Scheme

module

public import Astra.DegreeMesh

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

theorem firstHit_spec (L : Type*) [Fintype L] (N : ℕ) (f : ℕ → ℝ) :
    meshHit L N f (firstHit L N f) ∧ ∀ i < firstHit L N f, ¬meshHit L N f i := by
  classical
  exact ⟨Nat.find_spec (show ∃ j, meshHit L N f j from ⟨N,Or.inl rfl⟩),
    fun _ hi => Nat.find_min _ hi⟩

namespace Sym
variable (S : Sym L) {N : ℕ} (f : ℕ → ℝ)

def WithinMesh (N : ℕ) (f : ℕ → ℝ) :=
  ∀ j : ℕ, 0 < j → j < N → |f j-S.F (j*S.meshSize N)| ≤ meshError L N

def bracketLo (N : ℕ) (f : ℕ → ℝ) := max 0 (((firstHit L N f:ℝ)-2)*S.meshSize N)
def bracketHi (N : ℕ) (f : ℕ → ℝ) := firstHit L N f*S.meshSize N

omit [DecidableEq L] [Nontrivial L] in
theorem bracket_width (N : ℕ) : S.bracketHi N f-S.bracketLo N f ≤ 2/(N*S.r^2) := by
  apply (sub_le_sub (le_refl (S.bracketHi N f)) (le_max_right _ _)).trans_eq
  unfold bracketHi meshSize
  ring

theorem bracket_upper (hq : 5 ≤ Fintype.card L) (hn : 2 ≤ N) (hf : S.WithinMesh N f) :
    S.threshold ≤ S.bracketHi N f := by
  have hp := (show 0 < 2 by decide).trans_le hn
  unfold bracketHi
  rcases (firstHit_spec L N f).1 with he|⟨hi,hj,hh⟩
  · rw [he,S.mesh_length hp]
    exact (S.threshold_bounds hq).2.le
  have ht := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hi) (S.mesh_pos hp)
  exact ((S.positive_iff ht).mp
    (by linarith only [hh,(abs_le.mp (hf _ hi hj)).2])).le

theorem bracket_lower (hq : 5 ≤ Fintype.card L) (hn : 2 ≤ N) (hf : S.WithinMesh N f) :
    S.bracketLo N f ≤ S.threshold := by
  have hp := (show 0 < 2 by decide).trans_le hn
  apply max_le S.threshold_pos.le
  let j := firstHit L N f
  have he := (firstHit_spec L N f).1
  have hu : j ≤ N := by
    rcases he with hh|hh
    · exact hh.le
    exact hh.2.1.le
  have hs := S.mesh_pos hp
  by_contra! hl
  have hbig : 2 < j := by
    by_contra! hj
    have hh : (firstHit L N f:ℝ) ≤ 2 := by exact_mod_cast hj
    exact (hl.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hs.le)).not_ge
      S.threshold_pos.le
  have hi : 0 < j-1 := by omega
  have hj : j-1 < N := by omega
  have he' : S.threshold+S.meshSize N ≤ ((j-1:ℕ):ℝ)*S.meshSize N := by
    rw [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_one]
    change S.threshold < ((j:ℝ)-2)*S.meshSize N at hl
    linarith only [hl]
  have ht := S.mesh_forcing hq hj he'
  have ha := (abs_le.mp (hf _ hi hj)).1
  have heps : 0 < meshError L N := by have := qpos L;unfold meshError; positivity
  exact (firstHit_spec L N f).2 (j-1) (Nat.sub_lt (by omega : 0 < j) one_pos)
    (Or.inr ⟨hi,hj,by linarith only [ht,ha,heps]⟩)

/-- The outer grid and tolerance in Part II, (9). The estimates may in particular
    be rational, and no test of equality with zero is used. -/
theorem threshold_bracket (hq : 5 ≤ Fintype.card L) (hn : 2 ≤ N) (hf : S.WithinMesh N f) :
    S.threshold ∈ Set.Icc (S.bracketLo N f) (S.bracketHi N f) ∧
    S.bracketHi N f-S.bracketLo N f ≤ 2/(N*S.r^2) :=
  ⟨⟨S.bracket_lower f hq hn hf,S.bracket_upper f hq hn hf⟩,S.bracket_width f N⟩

end Sym
end Astra

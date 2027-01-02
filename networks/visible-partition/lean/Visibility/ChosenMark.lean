module
public import Visibility.UniversalCount

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout
namespace Net
variable {k : ℕ}

/-- Extend the training mark by zero on all validation vertices. -/
def pad (m : ℕ) (h : Mark (Fin k)) : Mark (Fin (k+m)) :=
  ⟨Fin.append h.val (fun _ => 0),fun i => by
    cases i using Fin.addCases
    · simpa using h.property _
    · simp⟩

namespace Experiment
variable (E : Experiment)

def front (m : ℕ) := E.w*m+m
instance front_ne (m : ℕ) [NeZero m] : NeZero (E.front m) :=
  ⟨((Nat.pos_of_ne_zero (NeZero.ne m)).trans_le (Nat.le_add_left _ _)).ne'⟩

def flag (m : ℕ) [NeZero m] : Graph (E.front m) → Prop :=
  accepts (k := E.w*m) (m := m) (Fin E.arity) E.order E.τ

def anchor (m : ℕ) [NeZero m] (g : Graph (E.front m)) :=
  pad m (output (k := E.w*m) (m := m) (Fin E.arity) E.order E.τ g)

def spacing := margin E.order E.τ E.s / 4

theorem spacing_pos : 0 < E.spacing :=
  div_pos (margin_pos _ E.τ_pos E.s_pos) (by norm_num)

theorem front_large : Tendsto E.front atTop atTop := expanded_size _

theorem size_pos (m : ℕ) [NeZero m] : 0 < E.size m :=
  (Nat.pos_of_ne_zero (NeZero.ne m)).trans_le (Nat.le_add_left _ _)

end Experiment
end Net

namespace SBM
open Net
variable {L C : Type*} [Fintype L] (M : SBM L) {k m : ℕ} [NeZero k]
    [NeZero (k+m)] {d : ℝ}

theorem pad_intensity (h : Mark (Fin k)) (x : Labels (k+m) L) (i : L) :
    M.intensity (pad m h) x i =
      (k:ℝ)/(↑(k+m:ℕ):ℝ) * M.intensity h (rows k m L x).1 i := by
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  simp only [intensity,pad,expect_uniform,Fintype.card_fin,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right,mul_zero,Finset.sum_const_zero,add_zero,rows_left]
  field_simp

theorem pad_separated (π : Grouping L C) (hkm : m ≤ k) (hd : 0 < d) (h : Mark (Fin k))
    (x : Labels (k+m) L) (he : M.Separated π (d/2) h (rows k m L x).1) :
    M.Separated π (d/4) (pad m h) x := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : (1:ℝ)/2 ≤ (k:ℝ)/(↑(k+m:ℕ):ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast (by omega : k+m ≤ 2*k)
  intro p hcross
  rw [M.pad_intensity,M.pad_intensity,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  exact le_trans (le_of_eq (by ring : d/4 = 1/2*(d/2)))
    (mul_le_mul hp (he p hcross) (half_pos hd).le (by positivity))

theorem anchor_separated (E : Experiment) (π : Grouping L (Fin E.claim))
    (hl : M.Classes π (M.leftLaw 1).val) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      prob (M.joint (E.front m) E.u) (fun z =>
        E.flag m z.2 ∧ ¬ M.Separated π E.spacing (E.anchor m z.2) z.1) ≤ ε := by
  obtain ⟨r,hr⟩ := M.enters_box.exists
  have hm := M.in_merge π zero_lt_one hl
  have ht := wrong_mark (j := E.order) π (Fin E.arity) E.width_pos E.s_pos E.u_pos E.u_lt
    E.training_rate (tolerance_pos r) (by simp : 1 ≤ (r:ℝ)+1) E.τ_pos hε
  filter_upwards [ht] with m hh
  intro inst
  have h' := @hh inferInstance inst M ⟨hr,hm⟩
  let A := fun z : Sample (E.w*m) L × Batch L (E.w*m) m =>
    result (Fin E.arity) E.order E.τ z ∧
      ¬ M.Separated π (margin E.order E.τ E.s/2)
        (selectedMark (Net.choice (Fin E.arity) E.order E.τ) z) z.1.1
  have he : prob (M.joint (E.front m) E.u) (fun z => A (observeSample z)) =
      prob (M.splitLaw E.s (E.w*m) m) A := by
    rw [prob,prob,splitLaw,expect_bind]
    exact M.train_holdout (E.training_rate _ m (Nat.pos_of_ne_zero (NeZero.ne m)) rfl)
      (fun x y => hit A (x,y))
  apply le_trans _ (he.le.trans h')
  apply prob_mono
  intro z hz
  exact ⟨hz.1,fun h => hz.2 (M.pad_separated π (Nat.le_mul_of_pos_left m E.width_pos)
    (margin_pos E.order E.τ_pos E.s_pos) _ z.1 h)⟩

end SBM
end Visibility

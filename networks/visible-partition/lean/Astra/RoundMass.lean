module

public import Astra.RoundBins

@[expose] public section
noncomputable section
namespace Astra.Scheme
open MeasureTheory FiniteLaw
variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] {M H : ℕ}

variable [NeZero M] [NeZero H]

omit [Nonempty L] [DecidableEq L] [NeZero M] in
theorem volume_le (b : Code L M) : volume b ≤ qreal L := by
  have hh (a : L) : part b a ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ (b a).isLt)) (Nat.cast_nonneg M)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  simpa [qreal,volume] using he

def quantize (M H : ℕ) [NeZero M] (μ : Law L) : Table L M H :=
  encode H (bins M μ).message

omit [Nonempty L] in
theorem portion_round (μ : Law L) (b : Code L M) :
    portion (quantize M H μ) b ≤ (bins M μ).weight b ∧
    (bins M μ).weight b-portion (quantize M H μ) b ≤ 1/(H:ℝ) :=
  part_control (M := H) (bins M μ).message b

omit [Nonempty L] in
theorem quantize_ready {μ : Law L} (hm : Centered μ) : feasible (quantize M H μ) := by
  intro a
  apply sub_nonneg.mpr
  have hi := bin_integral M μ (fun b => part b a)
  have hh := integral_mono hi.1 (compact_int (coord_cont a)) (fun x => (part_control x a).1)
  rw [hi.2,hm a] at hh
  refine le_trans ?_ hh
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
    (portion_round μ b).1 (by unfold part; positivity)

omit [Nonempty L] in
theorem assigned (μ : Law L) (b : Code L M) :
    portion (quantize M H μ) b * volume b ≤ (bins M μ).weight b := by
  by_cases hh : ∃ x : Msg L, encode M x = b
  · obtain ⟨x,rfl⟩ := hh
    exact (mul_le_of_le_one_right (portion_nonneg _ _) (volume_bounds M x).1).trans
      (portion_round μ _).1
  have hz : {x | encode M x = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun x he => hh ⟨x,he⟩
  have he : (bins M μ).weight b = 0 := by
    change μ.toMeasure.real {x | encode M x = b} = 0
    rw [hz,measureReal_empty]
  exact (mul_nonpos_of_nonpos_of_nonneg ((portion_round μ b).1.trans_eq he)
    (volume_pos _)).trans_eq he.symm

theorem loss_mass (μ : Law L) :
    ∑ i, missing (quantize M H μ) i ≤ qreal L/M + Fintype.card (Code L M)*(1/(H:ℝ)*qreal L) := by
  have hi := bin_integral M μ volume
  have hh := integral_mono (integrable_const (1-qreal L/M)) hi.1
    (fun x => sub_le_comm.mp (volume_bounds M x).2)
  rw [hi.2,integral_const,probReal_univ,one_smul] at hh
  have hu (b : Code L M) : (bins M μ).weight b*volume b -
      portion (quantize M H μ) b*volume b ≤ 1/(H:ℝ)*qreal L := by
    rw [← sub_mul]
    exact mul_le_mul (portion_round μ b).2 (volume_le b) (volume_pos _) (by positivity)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hu b)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [missing_sum]
  unfold expect at hh
  linarith only [he,hh]

end Astra.Scheme

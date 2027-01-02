module
public import Visibility.DirectionGap
public import Visibility.CodePoint

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
open Quadrature
universe u
abbrev Kind := ULift.{u} (Option (Fin 4))

def sizeIndex (i : Kind) := (Fintype.equivFin Kind i).val

theorem sizeIndex_small (i : Kind) : sizeIndex i < 5 := by
  have h : Fintype.card Kind = 5 := by simp
  exact (Fintype.equivFin Kind i).isLt.trans_eq h

def reference : Mother Kind where
  prior := uniform Kind
  full _ := by
    rw [uniform]
    dsimp
    positivity
  w i := 8 + (sizeIndex i:ℝ)
  pos i := by positivity

theorem reference_range (i : Kind) : reference.w i ∈ Set.Icc (8:ℝ) 13 := by
  have h : (sizeIndex i:ℝ) < 5 := by exact_mod_cast sizeIndex_small i
  change 8+(sizeIndex i:ℝ) ∈ _
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (sizeIndex i)]

theorem reference_inj : Function.Injective reference.{u}.w := by
  intro i j h
  apply (Fintype.equivFin Kind).injective
  apply Fin.ext
  change 8 + (sizeIndex i:ℝ) = 8 + (sizeIndex j:ℝ) at h
  exact Nat.cast_injective (R := ℝ) (add_left_cancel h)

def profile (x : Code) : Hidden Kind where
  r i := activation x i.down
  valid i := activation_range x i.down
  a := 0
  range := by norm_num

theorem separated :
    ∃ K : ℝ, 0 < K ∧ ∀ x y k, diverge x y k →
      1 ≤ K*9^k * reference.{u}.delta (profile x) (profile y) := by
  obtain ⟨C,hC,h⟩ := Mother.direction_gap reference_inj.{u} (fun i => (reference_range i).2)
  refine ⟨900*C,by positivity,fun x y k hk => ?_⟩
  obtain ⟨i,hi⟩ := activation_gap hk
  have ht := (pow_le_pow_left₀ (by positivity) hi 2).trans
    (h (profile x) (profile y) ⟨none⟩ rfl ⟨i⟩)
  rw [div_pow,one_pow,one_div,inv_le_iff_one_le_mul₀ (by positivity),
    mul_pow,← pow_mul,mul_comm k 2,pow_mul] at ht
  norm_num at ht
  linarith only [ht]

end NoFinest
end Visibility

module
public import Visibility.TensorInfo

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin MeasureTheory
variable {L Y Z : Type*} [Fintype L] [Fintype Y] [Fintype Z] {n : ℕ} (W : Side L Y)

def atLabel (i : Fin n) : Side (Labels n L) Y where
  kernel x := W.kernel (x i)
  base := W.base
  positive _ _ := W.positive _ _
  full := W.full

def column (n : ℕ) := tensor (fun i : Fin n => W.atLabel i)

def zipEquiv (n : ℕ) (Y Z : Type*) :
    (Fin n → Y) × (Fin n → Z) ≃ (Fin n → Y × Z) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def column_append (V : Side L Z) (n : ℕ) :
    ((W.column n).append (V.column n)).Iso ((W.append V).column n) where
  e := zipEquiv n Y Z
  channel x z := (Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => (W.kernel (x i)).weight (z.1 i))
    (g := fun i => (V.kernel (x i)).weight (z.2 i))).symm
  base z := (Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => W.base.weight (z.1 i)) (g := fun i => V.base.weight (z.2 i))).symm

def average (μ : Law L) := ∫ u, W.cost u ∂μ.toMeasure

theorem cost_output (P : FiniteLaw L) : W.info P = W.cost ⟨P.weight,P.nonneg,P.total⟩ := by
  exact W.coord_info ⟨P.weight,P.nonneg,P.total⟩

variable [DecidableEq L]

theorem at_info (P : FiniteLaw (Labels n L)) (i : Fin n) :
    (W.atLabel i).info P = W.cost (SBM.vertex i P) := by
  have he : P.output (W.atLabel i).kernel = (Pin.marginal P (SBM.labelsAt n i)).output W.kernel := by
    apply weights_ext
    intro y
    exact (marginal_eval P (SBM.labelsAt n i) fun a => (W.kernel a).weight y).symm
  rw [info,price,he,SBM.vertex,Pin.message,← cost_output]
  rfl

variable [NeZero n]

theorem sum_info (P : FiniteLaw (Labels n L)) :
    ∑ i : Fin n, (W.atLabel i).info P = n * W.average (SBM.emp P) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  simp only [W.at_info,average,SBM.emp,empirical_eval _ _ _ W.cost_cont,expect_uniform,
    Fintype.card_fin,mul_div_cancel₀ _ hn.ne']
  rfl

theorem column_lower (P : FiniteLaw (Labels n L)) :
    n * W.average (SBM.emp P) ≤ (W.column n).info P :=
  (W.sum_info P).symm.le.trans (tensor_lower P _)

theorem column_upper (P : FiniteLaw (Labels n L)) :
    (W.column n).info P ≤
      n * condition (W.column n).kernel (fun Q => W.average (SBM.emp Q)) P := by
  apply (tensor_upper (fun i : Fin n => W.atLabel i) P).trans_eq
  simp only [condition,W.sum_info,expect_mul_left]
  rfl

end Side
end Visibility

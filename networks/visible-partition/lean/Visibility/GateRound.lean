module
public import Visibility.ChannelEstimate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X) (h : ∀ Q, |F Q| ≤ B)

def round (A : Fin n → Side X Y) := Side.tensor fun i => gate (A i) hp

include h in
theorem gate_step (A : Side X Y) :
    |condition (gate A hp).kernel F P-F P| ≤ 2*p*B := by
  change |excess (gate A hp) F P| ≤ _
  rw [gate_excess,abs_mul,abs_of_pos hp.1]
  have he : |condition A.kernel F P| ≤ B := abs_expect_le _ fun _ => h _
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add he (h P))) hp.1.le).trans_eq (by ring)

theorem empty_column (A : Fin 0 → Side X Y) : condition (Side.tensor A).kernel F P = F P := by
  have he (z : Fin 0 → Y) : P.posterior (Side.tensor A).kernel z = P := by
    have hv (x) : ((Side.tensor A).kernel x).weight z = 1 := by simp [Side.tensor,FiniteLaw.pi]
    have ho : (P.output (Side.tensor A).kernel).weight z = 1 := by
      change P.expect (fun x => ((Side.tensor A).kernel x).weight z) = _
      simp only [hv,expect_const]
    apply weights_ext
    intro x
    have hh := P.bayes (Side.tensor A).kernel x z
    rwa [ho,hv,mul_one,one_mul] at hh
  simp only [condition,he,expect_const]

theorem round_split (A : Fin (n+1) → Side X Y) :
    condition (round hp A).kernel F P =
    condition (gate (A 0) hp).kernel
      (condition (round hp (fun i : Fin n => A i.succ)).kernel F) P := by
  rw [round,← (Side.split_tensor _).condition_eq,Side.append_condition]
  rfl

include h in
theorem round_move (A : Fin n → Side X Y) :
    |condition (round hp A).kernel F P-F P| ≤ n*(2*p*B) := by
  induction n generalizing P with
  | zero => rw [round,empty_column,sub_self,abs_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [round_split,Nat.cast_succ,add_mul,one_mul]
    apply (abs_sub_le _ (condition (gate (A 0) hp).kernel F P) _).trans
    apply add_le_add _ (gate_step P hp F h _)
    simp only [condition,← expect_sub]
    exact abs_expect_le _ fun _ => ih _ _

include h in
theorem round_error (A : Fin n → Side X Y) :
    |condition (round hp A).kernel F P-F P - p*∑ i, excess (A i) F P| ≤
    (n:ℝ)^2*(2*p^2*B) := by
  induction n generalizing P with
  | zero => simp [round,empty_column]
  | succ n ih =>
    let R := round hp (fun i : Fin n => A i.succ)
    let H := fun Q => condition R.kernel F Q-F Q
    have hh (Q) : |H Q| ≤ n*(2*p*B) := round_move Q hp F h _
    have he := gate_step P hp H hh (A 0)
    have hr := ih P (fun i => A i.succ)
    have ha : condition (round hp A).kernel F P-F P - p*∑ i, excess (A i) F P =
        (condition (gate (A 0) hp).kernel H P - H P) +
        (condition R.kernel F P-F P-p*∑ i : Fin n, excess (A i.succ) F P) := by
      have eq : condition (gate (A 0) hp).kernel H P =
          condition (round hp A).kernel F P - condition (gate (A 0) hp).kernel F P := by
        rw [round_split]
        simp only [H,R,condition,expect_sub]
      rw [eq,Fin.sum_univ_succ,gate_condition]
      change _ = (_ - (condition R.kernel F P-F P)) + _
      rw [excess];ring
    rw [ha,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    apply (add_le_add he hr).trans
    have hb := (abs_nonneg _).trans (h P)
    linarith only [mul_nonneg (sq_nonneg p) hb]

end MarkFlow
end Visibility

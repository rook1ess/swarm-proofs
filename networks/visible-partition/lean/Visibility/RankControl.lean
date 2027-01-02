module
public import Visibility.RankEdges
public import Visibility.BernoulliEnvelope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Real Quadrature
variable {n : ℕ} {D a C : ℝ} {w : Fin n → ℝ}

theorem rank_cap (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) (e : Edge n) :
    rankRate w e ∈ Set.Icc (0:ℝ) (D^2/n) := by
  constructor
  · exact div_nonneg (mul_nonneg (hw _).1 (hw _).1) (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sq]
  exact mul_le_mul (hw _).2 (hw _).2 (hw _).1 ((hw e.val.1).1.trans (hw e.val.1).2)

theorem signal_cap (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) (ha : a ∈ Set.Ico (0:ℝ) 1)
    (x : Fin n → Spin) (e : Edge n) :
    signalRate w a x e ∈ Set.Icc (0:ℝ) (2*D^2/n) := by
  have hu (i j : Spin) : signal a i j ≤ 2 := by
    have h : -1 ≤ sign i*sign j := by
      nlinarith [sign_small i,sign_small j,sq_nonneg (sign i+sign j)]
    unfold signal
    linarith only [mul_le_mul_of_nonneg_left h ha.1,ha.2]
  have he : signalRate w a x e =
      signal a (x e.val.1) (x e.val.2) * rankRate w e := by
    unfold signalRate rankRate;ring
  have hr := rank_cap hw e
  rw [he,mul_div_assoc]
  exact ⟨mul_nonneg (signal_pos ha _ _).le hr.1,mul_le_mul (hu _ _) hr.2 hr.1 (by norm_num)⟩

theorem rank_square (hn : 0 < (n:ℝ)) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) :
    ∑ e, rankRate w e ^ 2 ≤ (D^2)^2 := by
  have hi := Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hi
  have hc : (Fintype.card (Edge n):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hi
  apply (Finset.sum_le_sum fun e _ =>
    pow_le_pow_left₀ (rank_cap hw e).1 (rank_cap hw e).2 2).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by field_simp)

theorem rank_lower (hn : 0 < (n:ℝ)) (hu : 2*D^2 ≤ n)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) (g : Graph n) :
    exp (-2*(D^2)^2) * baseTerm w (count g) (degrees g) ≤ point (rankRate w) g := by
  have hp (e) : rankRate w e ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨(rank_cap hw e).1,(rank_cap hw e).2.trans ((div_le_iff₀ hn).mpr (by linarith))⟩
  have hab := absent_lower hp g
  rw [rank_sum] at hab
  have hf : exp (-2*(D^2)^2 - massRate w) ≤ absent g (rankRate w) :=
    (exp_le_exp.mpr (by linarith [diag_nonneg w,rank_square hn hw])).trans hab
  rw [point_eq (fun e => ⟨(hp e).1,(hp e).2.trans (by norm_num)⟩),rank_prod,baseTerm]
  have h : 0 ≤ (∏ i, w i ^ degrees g i)/(n:ℝ)^count g :=
    div_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (hw i).1 _)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hf h)
  rw [sub_eq_add_neg,Real.exp_add]
  exact le_of_eq (by ring)

end Listing
end Visibility

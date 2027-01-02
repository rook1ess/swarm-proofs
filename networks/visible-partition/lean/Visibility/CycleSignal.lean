module
public import Visibility.CycleCovariance
public import Visibility.CriticalResult

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

namespace Cycles
open Finset Function Critical
variable {n k : ℕ}

def spin (x : Loop k n) (σ : Bits n) (i : Pos k) :=
  2 * (sign (σ (x i)) * sign (σ (x (i+1))))

theorem full_spin (x : Loop k n) (σ : Bits n) : ∏ i, spin x σ i = 2^(k+3) := by
  have he : (∏ i, sign (σ (x (i+1)))) = ∏ i, sign (σ (x i)) :=
    Equiv.prod_comp (Equiv.addRight (1:Pos k)) (fun i => sign (σ (x i)))
  have hh (i) : sign (σ (x i)) * sign (σ (x i)) = 1 := by
    unfold sign
    split <;> norm_num
  simp only [spin,prod_mul_distrib,he,prod_const,card_univ,Fintype.card_fin]
  rw [← prod_mul_distrib]
  simp [hh]

theorem partial_spin (x : Loop k n) {s : Finset (Pos k)} (hn : s ≠ ∅) (hu : s ≠ univ) :
    (model.iid n).expect (fun σ => ∏ i ∈ s, spin x σ i) = 0 := by
  obtain ⟨i,hi,hj⟩ := exit_edge (nonempty_iff_ne_empty.mpr hn) hu
  have he (σ : Bits n) (b : Bool) :
      (∏ j ∈ s, spin x (update σ (x (i+1)) b) j) =
        (∏ j ∈ s.erase i, spin x σ j) * (2 * (sign (σ (x i)) * sign b)) := by
    rw [← prod_erase_mul _ _ hi]
    apply congrArg₂ (· * ·)
    · refine prod_congr rfl fun j hj' => ?_
      have h1 : x j ≠ x (i+1) := x.injective.ne fun e => hj (e ▸ (mem_erase.mp hj').2)
      have h2 : x (j+1) ≠ x (i+1) := x.injective.ne
        (fun e => (mem_erase.mp hj').1 (add_right_cancel e))
      simp [spin,update_of_ne h1,update_of_ne h2]
    · simp [spin]
  change (FiniteLaw.pi (fun _ : Fin n => fair)).expect _ = 0
  rw [← average_invariant (fun _ : Fin n => fair) (x (i+1))]
  apply Eq.trans _ ((model.iid n).expect_const _)
  apply FiniteLaw.expect_congr
  intro σ
  rw [average,fair_mean,he,he]
  simp [sign]

theorem intensity_moment (x : Loop k n) :
    (model.iid n).expect (fun σ =>
      ∏ i, 4 * model.kernel (σ (x i)) (σ (x (i+1)))) = 4^(k+3) + 2^(k+3) := by
  have h (σ : Bits n) (i) : 4 * model.kernel (σ (x i)) (σ (x (i+1))) =
      spin x σ i + 4 := by simp only [model,spin]; ring
  simp only [h,Fintype.prod_add,expect_fintype_sum,expect_mul_right]
  rw [sum_eq_add ∅ univ (by exact (univ_nonempty.ne_empty).symm) (fun s _ hs => by rw [partial_spin x hs.1 hs.2,zero_mul])
    (by simp) (by simp)]
  simp [full_spin,Pos]

theorem alt_safe (hn : 6 ≤ (n:ℝ)) : safe model 4 n 6 := by
  intro x e
  have hp : 0 < (n:ℝ) := by linarith
  rw [Model.rate,actual]
  split <;> constructor
  all_goals first
    | exact ⟨by positivity,(div_le_one hp).mpr (by linarith)⟩
    | exact div_le_div_of_nonneg_right (by norm_num) hp.le

theorem null_safe (hn : 6 ≤ (n:ℝ)) : safe erased 4 n 6 := by
  intro x e
  have hp : 0 < (n:ℝ) := by linarith
  rw [Model.rate,null_intensity]
  exact ⟨⟨by positivity,(div_le_one hp).mpr (by linarith)⟩,div_le_div_of_nonneg_right
    (by norm_num) hp.le⟩

theorem alt_moment (hn : 6 ≤ (n:ℝ)) (x : Loop k n) :
    (model.law n 4).expect (occurs x) = (4^(k+3)+2^(k+3)) / (n:ℝ)^(k+3) := by
  rw [occurs,event_law _ _ (alt_safe hn)]
  simp only [rate_prod,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    FiniteLaw.expect_div,intensity_moment]

theorem null_moment (hn : 6 ≤ (n:ℝ)) (x : Loop k n) :
    (erased.law n 4).expect (occurs x) = 4^(k+3) / (n:ℝ)^(k+3) := by
  rw [occurs,event_law _ _ (null_safe hn)]
  simp only [rate_prod,null_intensity,prod_const,card_univ,Fintype.card_fin,FiniteLaw.expect_const,div_pow]

def fraction (n m : ℕ) := (n.descFactorial m : ℝ) / (n:ℝ)^m

theorem fraction_nonneg (n m : ℕ) : 0 ≤ fraction n m := by unfold fraction; positivity

theorem fraction_le (n m : ℕ) (hn : 0 < (n:ℝ)) : fraction n m ≤ 1 := by
  rw [fraction, div_le_one (by positivity)]
  exact_mod_cast Nat.descFactorial_le_pow n m

theorem mean_alt (hn : 6 ≤ (n:ℝ)) (k : ℕ) :
    (model.law n 4).expect (count k) = fraction n (k+3) * (4^(k+3)+2^(k+3)) := by
  unfold count
  simp only [expect_fintype_sum,alt_moment hn,sum_const,card_univ,nsmul_eq_mul,
    Loop,Pos,Fintype.card_embedding_eq,Fintype.card_fin,fraction]
  ring

theorem mean_null (hn : 6 ≤ (n:ℝ)) (k : ℕ) :
    (erased.law n 4).expect (count k) = fraction n (k+3) * 4^(k+3) := by
  unfold count
  simp only [expect_fintype_sum,null_moment hn,sum_const,card_univ,nsmul_eq_mul,
    Loop,Pos,Fintype.card_embedding_eq,Fintype.card_fin,fraction]
  ring

end Cycles
end Visibility

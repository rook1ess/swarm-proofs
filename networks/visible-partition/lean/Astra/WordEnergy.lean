module

public import Astra.SingleLower

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw
variable {L : Type} [Fintype L] {k : ℕ} {D : Evaluator L}

def coord (a : L) (u : Msg L) := u.val a

theorem coord_sample (a : L) : SampleTest 1 (coord a) := by
  classical
  have he (u : Msg L) : u.val a = ∑ i, u.val i*(if i=a then 1 else 0) := by simp
  rw [show coord a = _ from funext he]
  exact .step (fun i _ => if i=a then 1 else 0) fun _ => .zero _ (by split <;> norm_num)

def wordMass (w : Labels k L) (u : Msg L) := (sampleLaw u k).weight w

theorem word_cont (w : Labels k L) : Continuous (wordMass w) :=
  continuous_finsetProd Finset.univ fun i _ => coord_cont (w i)

theorem word_power (u v : Msg L) (k : ℕ) :
    tensor coord u v^k = ∑ w : Labels k L, wordMass w u * wordMass w v := by
  change (∑ i, u.val i*v.val i)^k = ∑ w : Labels k L, (∏ i, u.val (w i))*(∏ i, v.val (w i))
  simp only [← Finset.prod_mul_distrib]
  have he : (∏ _ : Fin k, ∑ i, u.val i*v.val i) = _ :=
    Fintype.prod_sum (fun (_ : Fin k) (i : L) => u.val i*v.val i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using! he

def wordEnergy (D : Evaluator L) (k : ℕ) := ∑ w : Labels k L, (D (wordMass w))^2

theorem word_quadratic (hd : LinearEval D) (k : ℕ) :
    D (fun u => D (fun v => tensor coord u v^k)) = wordEnergy D k := by
  have he u : D (fun v => tensor coord u v^k) =
      ∑ w : Labels k L, D (wordMass w)*wordMass w u := by
    simp_rw [word_power]
    rw [hd.sum _ (fun w v => wordMass w u*wordMass w v)
      (fun w => continuous_const.mul (word_cont w))]
    exact Finset.sum_congr rfl fun w _ => by rw [hd.scale (word_cont w),mul_comm]
  simp_rw [he]
  rw [hd.sum _ (fun w u => D (wordMass w)*wordMass w u)
    (fun w => continuous_const.mul (word_cont w))]
  exact Finset.sum_congr rfl fun w _ => by rw [hd.scale (word_cont w),sq]

theorem word_square (hd : LinearEval D) {f : Msg L → ℝ} (hf : SampleTest k f) :
    (D f)^2 ≤ Fintype.card (Labels k L) * wordEnergy D k := by
  obtain ⟨g,hg,rfl⟩ := hf.word
  have he (u : Msg L) : (sampleLaw u k).expect g = ∑ w, g w*wordMass w u :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [he]
  rw [hd.sum _ (fun w u => g w*wordMass w u) (fun w => continuous_const.mul (word_cont w))]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [Finset.card_univ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro w _
  rw [hd.scale (word_cont w),mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using sq_le_sq' (abs_le.mp (hg w)).1 (abs_le.mp (hg w)).2)

end Astra

module
public import Visibility.VertexLimit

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)


theorem gate_charge (k : ℕ) :
    charges P W (gate V hp) (k+1) =
      charges P W (gate V hp) k + p*values P W (gate V hp) V.info k := by
  rw [← sub_eq_iff_eq_add',more_charge]
  simp only [values,condition,gate_info,expect_mul_left]

theorem binomial_charge [DecidableEq I] (s : Finset I) :
    charges P W (gate V hp) s.card =
      (coins (fun _ : I => p)).expect (fun x => charges P W V (tally s x)) := by
  induction s using Finset.induction_on with
  | empty => simp [tally,first_charge]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,gate_charge,ih,binomial_law P W V hp V.info s,
      tally_insert hi (Set.Ioo_subset_Icc_self hp)]
    simp only [← expect_mul_left,← expect_add]
    apply expect_congr
    intro x
    unfold DegreeTest.advance
    linarith only [congrArg (fun z => p*z) (more_charge P W V (tally s x))]

theorem charge_approx (hB : 0 ≤ B) (h : ∀ Q, |V.info Q| ≤ B) (m : ℕ) :
    |charges P W (gate V hp) m-poissonAverage (charges P W V) (m*p)| ≤
      9*(W.info P+B)*exp (m*p)*(m*p^2) := by
  have hu : Growth (charges P W V) (W.info P+B) := by
    intro k
    apply (charge_limit P W V hB h k).trans
    apply mul_le_mul_of_nonneg_left _ (add_nonneg (W.info_pos P) hB)
    exact_mod_cast Nat.succ_le_of_lt (@Nat.lt_two_pow_self k)
  have he := binomial_charge P W V hp (Finset.univ : Finset (Fin m))
  simp only [Finset.card_univ,Fintype.card_fin] at he
  rw [he]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    bernoulli_sum (p := fun _ : Fin m => p) (fun _ => Set.Ioo_subset_Icc_self hp) hu Finset.univ

theorem charge_limit_gate (hz : 0 ≤ z) :
    Tendsto (fun p => charges P W (lowGate V p) (slots z p)) (𝓝[>] 0)
      (𝓝 (poissonAverage (charges P W V) z)) := by
  obtain ⟨B,hB,h⟩ := bound_exists V
  have hc := (poissonAverage_hasDerivAt (charges P W V) (W.info P+B)
    (add_nonneg (W.info_pos P) hB) (charge_limit P W V hB h) z).continuousAt
  have hm := slots_limit hz
  have he := (((Real.continuous_exp.continuousAt.tendsto.comp hm).const_mul
    (9*(W.info P+B))).mul (hm.mul gate_zero))
  simp only [mul_zero,Function.comp_def] at he
  have hl : Tendsto (fun p => charges P W (lowGate V p) (slots z p) -
      poissonAverage (charges P W V) (slots z p*p)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [positive_gate] with p hp
    rw [Real.norm_eq_abs,mul_assoc (slots z p:ℝ),← sq,lowGate,dite_eq_left hp]
    exact charge_approx P W V hp hB h _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hl.add (hc.tendsto.comp hm)

end MarkFlow
end Visibility

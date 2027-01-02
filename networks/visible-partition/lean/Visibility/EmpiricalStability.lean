module
public import Visibility.FinitePenalty

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Star
open MeasureTheory
variable {L : Type*} [Fintype L] {n : ℕ} [NeZero n]

def pool (v : Fin n → Msg L) : Law L :=
  pooled (uniform (Fin n)) fun i => ⟨Measure.dirac (v i),inferInstance⟩

theorem pool_eval (f : C(Msg L,ℝ)) (v : Fin n → Msg L) :
    eval f (pool v) = (uniform (Fin n)).expect fun i => f (v i) := by
  apply Eq.trans (pooled_eval (uniform (Fin n))
    (fun i => ⟨Measure.dirac (v i),inferInstance⟩) f.continuous)
  exact expect_congr _ fun _ => integral_dirac _ _

def shiftDist (u : Fin (n+1) → Msg L) (v : Fin n → Msg L) :=
  1/((n:ℝ)+1) + (uniform (Fin n)).expect fun i => distance₁ (u i.succ) (v i)

theorem shift_eval (f : C(Msg L,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (u : Fin (n+1) → Msg L) (v : Fin n → Msg L),
      |eval f (pool u)-eval f (pool v)| ≤ ε + C*shiftDist u v := by
  obtain ⟨c,hc,h⟩ := uniform_penalty f hε
  refine ⟨2*‖f‖+c,by positivity,?_⟩
  intro n _ u v
  let p := uniform (Fin n)
  let μ := p.expect (fun i => f (u i.succ))
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have he : eval f (pool u) - μ = (f (u 0)-μ) / (n+1) := by
    rw [pool_eval]
    unfold μ p
    simp only [expect_uniform,Fintype.card_fin,Nat.cast_succ]
    rw [Fin.sum_univ_succ]
    field_simp
    ring
  have h₁ : |eval f (pool u) - μ| ≤ 2*‖f‖ * (1/(n+1)) := by
    rw [he,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),← mul_div_assoc,mul_one,two_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (f.norm_coe_le_norm _) (p.abs_expect_le (fun _ => f.norm_coe_le_norm _)))) (by positivity)
  let D := fun i : Fin n => distance₁ (u i.succ) (v i)
  have h₂ : |μ - eval f (pool v)| ≤ ε + c*p.expect D := by
    rw [pool_eval]
    unfold μ p
    rw [← expect_sub]
    apply (abs_expect_sum _ _).trans
    apply (expect_mono _ (fun i : Fin n => h (u i.succ) (v i))).trans_eq
    rw [expect_add,expect_const,expect_mul_left]
  have hp : 0 ≤ p.expect D := expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (abs_sub_le _ μ _).trans
  apply (add_le_add h₁ h₂).trans
  change _ ≤ ε+(2*‖f‖+c)*(1/(n+1)+p.expect D)
  linarith [mul_nonneg (norm_nonneg f) hp,show 0 ≤ c*(1/((n:ℝ)+1)) by positivity]

theorem shift_stable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {F : Z × Law L → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (z : Z) (u : Fin (n+1) → Msg L) (v : Fin n → Msg L),
      |F (z,pool u)-F (z,pool v)| ≤ ε+C*shiftDist u v := by
  obtain ⟨s,B,hB,h⟩ := law_penalty hF (half_pos hε)
  let δ := ε/2 / (B*(s.card+1))
  have hd : 0 < δ := by unfold δ; positivity
  choose c hc he using fun f : C(Msg L,ℝ) => shift_eval f hd
  refine ⟨B*∑ f ∈ s, c f,mul_nonneg hB.le (Finset.sum_nonneg fun f _ => hc f),?_⟩
  intro n _ z u v
  apply (h z (pool u) (pool v)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := s) fun f _ => he f n u v) hB.le)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
  have hh : δ * (B*(s.card+1)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_pos hB hd]

end Star
end Visibility

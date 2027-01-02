module

public import Astra.Reveal

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L) {k : ℕ}

theorem mixture_cost (v : Children L k) :
    (∑ a, Λ (S.branch a v)) / qreal L ≤ Λ (S.norm v) + S.norm v*Real.log (qreal L) := by
  have hn : ∑ a, S.branch a v = qreal L*S.norm v := by
    rw [norm, mul_div_cancel₀ _ (qpos L).ne']
  have he (a : L) : Λ (S.branch a v) ≤
      S.branch a v * (Real.log (qreal L) + Real.log (S.norm v)) - S.branch a v + 1 := by
    have hb := Finset.single_le_sum (f := fun i => S.branch i v)
      (fun i _ => (S.branch_pos i v).le) (Finset.mem_univ a)
    rw [hn] at hb
    have hl := Real.log_le_log (S.branch_pos a v) hb
    rw [Real.log_mul (qpos L).ne' (S.norm_pos v).ne'] at hl
    unfold Λ
    linarith [mul_le_mul_of_nonneg_left hl (S.branch_pos a v).le]
  rw [div_le_iff₀ (qpos L)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => he a)).trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,hn,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Λ qreal
  ring

variable [DecidableEq L] {μ : Law L} {t : ℝ}

theorem site_lower (hm : Centered μ) (k : ℕ) :
    (k : ℝ)*S.coupling (reveal L) μ ≤ S.site μ k + Real.log (qreal L) := by
  have hc (a : L) : Continuous (fun v : Children L k => Λ (S.branch a v)) := by
    have hh := S.branch_cont (k := k) a
    exact ((hh.mul (hh.log fun v => (S.branch_pos a v).ne')).sub hh).add continuous_const
  have hi : Continuous (fun v : Children L k => Λ (S.norm v)) :=
    ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub
      S.norm_cont).add continuous_const
  have h₁ : Integrable (fun v => (∑ a, Λ (S.branch a v))/qreal L) (draws μ k) :=
    compact_int ((continuous_finsetSum _ fun a _ => hc a).div_const _)
  have h₂ : Integrable (fun v => S.norm v*Real.log (qreal L)) (draws μ k) :=
    (compact_int S.norm_cont).mul_const _
  have h := integral_mono h₁ ((compact_int hi).add h₂) (fun v => S.mixture_cost v)
  simp only [Pi.add_apply] at h
  rw [integral_add (compact_int hi) h₂,integral_mul_const,S.norm_mean hm,one_mul,integral_div,
    integral_finsetSum _ (f := fun a v => Λ (S.branch a v)) (fun a _ => compact_int (hc a))] at h
  simp only [S.branch_entropy hm, ← Finset.mul_sum] at h
  rw [S.reveal_coupling, ← mul_div_assoc]
  exact h

theorem ψ_lower (ht : 0 ≤ t) (hm : Centered μ) :
    t*S.coupling (reveal L) μ ≤ S.ψ t μ + Real.log (qreal L) := by
  have hl := (pois_mean t).mul_right (S.coupling (reveal L) μ)
  have hr := (S.site_sum ht hm).add ((pois_total t).mul_right (Real.log (qreal L)))
  rw [one_mul] at hr
  rw [← hl.tsum_eq,← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro k
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (S.site_lower hm k) (pois_nonneg ht k)

theorem F_reveal_lower (ht : 0 ≤ t) :
    t/2*S.coupling (reveal L) (reveal L) - Real.log (qreal L) ≤ S.F t := by
  have h : S.Φ t (reveal L) ≤ S.F t :=
    S.ordered_bound ht reveal_centered (Or.inr (refines_reveal (S.bp_centered ht reveal_centered)))
  unfold Φ at h
  linarith [S.ψ_lower ht (reveal_centered (L := L))]

variable [Nontrivial L]

theorem positive_nonempty : S.positiveSet.Nonempty := by
  classical
  let c := S.coupling (reveal L) (reveal L)
  have hc : 0 < c := S.coupling_pos reveal_ne
  obtain ⟨t,ht⟩ := exists_gt (max 0 (2*Real.log (qreal L)/c))
  have ht' := (le_max_left _ _).trans_lt ht
  have hl := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨t,ht',lt_of_lt_of_le ?_ (S.F_reveal_lower ht'.le)⟩
  unfold c at hl
  linarith

theorem inverse_le : S.r⁻¹ ≤ S.threshold := S.threshold_lower S.positive_nonempty

theorem threshold_pos : 0 < S.threshold :=
  (inv_pos.mpr S.hr.1).trans_le S.inverse_le

end Astra.Sym

module

public import Astra.Belief

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

variable {L : Type*} [Fintype L] [Nonempty L]

theorem dirac_draws (L : Type*) [Fintype L] [Nonempty L] (k : ℕ) :
    ∀ᵐ v ∂draws (trivialLaw L) k, v = fun _ => origin L := by
  have he (i : Fin k) : ∀ᵐ v ∂draws (trivialLaw L) k, v i = origin L := by
    have h : ∀ᵐ v ∂(trivialLaw L).toMeasure, v = origin L := by
      change ∀ᵐ v ∂Measure.dirac (origin L), v = origin L
      simp
    exact (measurePreserving_eval (fun _ : Fin k => (trivialLaw L).toMeasure) i
      ).quasiMeasurePreserving.ae h
  exact (ae_all_iff.mpr he).mono fun _ h => funext h

theorem dirac_expect (k : ℕ) (f : Children L k → ℝ) :
    ∫ v, f v ∂draws (trivialLaw L) k = f (fun _ => origin L) := by
  have he : ∫ v, f v ∂draws (trivialLaw L) k =
      ∫ _v, f (fun _ => origin L) ∂draws (trivialLaw L) k :=
    integral_congr_ae ((dirac_draws L k).mono fun _ h => congrArg f h)
  rw [he]
  simp

@[simp] theorem Λ_one : Λ 1 = 0 := by simp [Λ]

namespace Sym

variable (S : Sym L)

theorem norm_origin (k : ℕ) :
    S.norm (fun _ : Fin k => origin L) = 1 := by
  simpa only [dirac_expect] using S.norm_mean (k := k) (trivial_centered (L := L))

theorem root_origin (k : ℕ) : S.root (fun _ : Fin k => origin L) = origin L := by
  apply Subtype.ext
  funext a
  have h := S.root_mean (k := k) (trivial_centered (L := L)) a
  rw [dirac_expect, S.norm_origin, one_mul] at h
  exact h

theorem fixed_trivial {t : ℝ} (ht : 0 ≤ t) : S.Fixed t (trivialLaw L) := by
  refine ⟨trivial_centered,?_⟩
  have : IsProbabilityMeasure (S.BP t (trivialLaw L)) := S.bp_prob ht trivial_centered
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [S.bp_int ht trivial_centered f.continuous]
  change _ = ∫ v, f v ∂Measure.dirac (origin L)
  simp only [dirac_expect, S.norm_origin, S.root_origin, one_mul, tsum_mul_right,
    (pois_total t).tsum_eq, integral_dirac]

theorem potential_trivial (t : ℝ) : S.Φ t (trivialLaw L) = 0 := by
  have he (k : ℕ) : S.site (trivialLaw L) k = 0 := by
    rw [site, dirac_expect, norm_origin, Λ_one]
  have hz : S.coupling (trivialLaw L) (trivialLaw L) = 0 := by
    change (∫ u, ∫ v, Λ (S.link u v) ∂Measure.dirac (origin L) ∂Measure.dirac (origin L)) = 0
    simp only [integral_dirac,S.link_origin,Λ_one]
  unfold Φ ψ
  rw [pois_expect]
  simp [he,hz]

theorem zero_mem {t : ℝ} (ht : 0 ≤ t) : 0 ∈ S.values t :=
  ⟨trivialLaw L,S.fixed_trivial ht,S.potential_trivial _⟩

omit [Nonempty L] in
theorem coupling_nonneg (μ ν : Law L) : 0 ≤ S.coupling μ ν :=
  integral_nonneg fun u => integral_nonneg fun v => Λ_nonneg (S.link_pos u v)

theorem link_upper (u v : Msg L) : S.link u v ≤ S.upper := by
  have h : (∑ a, u.val a * v.val a) ≤ 1 := by
    refine le_trans ?_ u.property.2.le
    apply Finset.sum_le_sum
    intro a _
    have hv := (Finset.single_le_sum (f := v.val) (fun i _ => v.property.1 i)
      (Finset.mem_univ a)).trans_eq v.property.2
    exact mul_le_of_le_one_right (u.property.1 a) hv
  unfold link upper
  have hq := qpos L
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq.le h) S.hr.1.le]

theorem row_upper (a : L) (v : Msg L) : S.row a v ≤ S.upper := by
  have hv := (Finset.single_le_sum (f := v.val) (fun i _ => v.property.1 i)
    (Finset.mem_univ a)).trans_eq v.property.2
  unfold row upper
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (qpos L).le hv) S.hr.1.le]

theorem norm_upper {k : ℕ} (v : Children L k) : S.norm v ≤ S.upper^k := by
  have hb (a : L) : S.branch a v ≤ S.upper^k := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (S.row_pos a (v i)).le) (fun i _ => S.row_upper a (v i))
    simpa only [branch, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  rw [norm,div_le_iff₀ (qpos L),mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,qreal] using
    Finset.sum_le_sum (s := Finset.univ) (fun a _ => hb a)

theorem site_nonneg (μ : Law L) (k : ℕ) : 0 ≤ S.site μ k :=
  integral_nonneg fun v => Λ_nonneg (S.norm_pos v)

theorem site_upper {μ : Law L} (hm : Centered μ) (k : ℕ) :
    S.site μ k ≤ (k : ℝ) * Real.log S.upper := by
  let c := (k : ℝ) * Real.log S.upper
  have hΛ : Continuous (fun v : Children L k => Λ (S.norm v)) :=
    ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub S.norm_cont).add
      continuous_const
  have hi : Integrable (fun v : Children L k => S.norm v) (draws μ k) := compact_int S.norm_cont
  have h (v : Children L k) : Λ (S.norm v) ≤ S.norm v * c - S.norm v + 1 := by
    unfold Λ
    have hh := Real.log_le_log (S.norm_pos v) (S.norm_upper v)
    rw [Real.log_pow] at hh
    exact add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left hh (S.norm_pos v).le) le_rfl) le_rfl
  apply (integral_mono (compact_int hΛ) (μ := draws μ k)
    (((hi.mul_const c).sub hi).add (integrable_const _)) h).trans_eq
  have hs : Integrable (fun v => S.norm v*c-S.norm v) (draws μ k) := (hi.mul_const c).sub hi
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add hs (integrable_const _),
    integral_sub (hi.mul_const c) hi, integral_mul_const, S.norm_mean hm]
  simp [c]

end Sym
end Astra

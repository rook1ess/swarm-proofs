module

public import Astra.Density

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter

variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L) {k : ℕ}
  {μ ν : Law L} {t : ℝ}

def mixedSite (m : Fin k → Law L) := ∫ z, Λ (S.norm z) ∂independent m
def testedMean (m : Fin k → Law L) (ν : Law L) :=
  ∫ z, S.tested (S.probe ν) z ∂independent m

def marginal (μ ν : Law L) (k : ℕ) := S.testedMean (fun _ : Fin k => μ) ν

theorem mixed_insert (m : Fin (k+1) → Law L) (i : Fin (k+1)) (h : Centered (m i)) :
    S.mixedSite m = S.mixedSite (m ∘ i.succAbove) +
      S.testedMean (m ∘ i.succAbove) (m i) := by
  have hc (j : ℕ) : Continuous (fun v : Children L j => Λ (S.norm v)) :=
    ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub S.norm_cont).add
      continuous_const
  unfold mixedSite testedMean
  rw [separate_child m i (hc (k+1))]
  simp only [S.norm_insert,S.site_increment h]
  exact integral_add (compact_int (hc k)) (compact_int (S.tested_cont (S.probe_cont (m i))))

theorem mixed_diff {m p : Fin k → Law L} {a b : Law L} (hm : ∀ i, Refines (m i) (p i))
    (ha : Refines a b) :
    S.testedMean m b - S.testedMean m a ≤ S.testedMean p b - S.testedMean p a := by
  have he (z : Children L k) :
      S.tested (fun u => S.probe b u - S.probe a u) z =
        S.tested (S.probe b) z - S.tested (S.probe a) z := by
    simp only [tested,mul_sub]
  have h := S.test_order hm (S.probe_diff_supported ha)
  simp only [he, integral_sub (compact_int (S.tested_cont (S.probe_cont b)))
    (compact_int (S.tested_cont (S.probe_cont a)))] at h
  exact h

theorem mixed_step (hm : Centered μ) (hn : Centered ν) (ho : Refines μ ν ∨ Refines ν μ)
    {s : Finset (Fin (k+1))} {i : Fin (k+1)} (hi : i ∉ s) :
    S.marginal μ ν k - S.marginal μ μ k ≤
      S.mixedSite (mixChild (fun _ => μ) (fun _ => ν) (insert i s)) -
      S.mixedSite (mixChild (fun _ => μ) (fun _ => ν) s) := by
  let M := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have hr : M (insert i s) ∘ i.succAbove = M s ∘ i.succAbove := child_rest _ _ _ _
  have hj : M (insert i s) i = ν := by simp [M,mixChild]
  have hj' : M s i = μ := by simp [M,mixChild,hi]
  have hc : Centered (M (insert i s) i) := hj.symm ▸ hn
  have hc' : Centered (M s i) := hj'.symm ▸ hm
  change _ ≤ S.mixedSite (M (insert i s)) - S.mixedSite (M s)
  rw [S.mixed_insert _ i hc,S.mixed_insert _ i hc',hr,hj,hj',add_sub_add_left_eq_sub]
  rcases ho with h | h
  · apply S.mixed_diff _ h
    intro j
    simp only [M,Function.comp_apply,mixChild]
    split
    · exact h
    · exact Refines.refl _
  · have hr' (j) : Refines ((M s ∘ i.succAbove) j) μ := by
      simp only [M,Function.comp_apply,mixChild]
      split
      · exact h
      · exact Refines.refl _
    have he := S.mixed_diff (p := fun _ => μ) hr' h
    unfold marginal
    linarith

theorem site_support (hm : Centered μ) (hn : Centered ν) (ho : Refines μ ν ∨ Refines ν μ)
    (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (S.marginal μ ν k - S.marginal μ μ k) ≤
      S.site ν (k+1) - S.site μ (k+1) := by
  let m := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have h (s : Finset (Fin (k+1))) :
      (s.card : ℝ) * (S.marginal μ ν k - S.marginal μ μ k) ≤
        S.mixedSite (m s) - S.site μ (k+1) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show m ∅ = fun _ => μ by funext; simp [m,mixChild]]
      have he : S.mixedSite (fun _ : Fin (k+1) => μ) = S.site μ (k+1) := rfl
      simp [he]
    | @insert i s hi ih =>
      have he := S.mixed_step hm hn ho hi
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      unfold m at *
      linarith
  have he := h Finset.univ
  rw [show m Finset.univ = fun _ => ν by funext; simp [m,mixChild],
    Finset.card_univ,Fintype.card_fin] at he
  exact he

theorem marginal_sum (ht : 0 ≤ t) (hm : Centered μ) (ν : Law L) :
    HasSum (fun k => pois t k * S.marginal μ ν k)
      (S.coupling (S.bpLaw ht hm) ν) :=
  S.test_series ht hm (S.probe_cont ν)


theorem site_sum (ht : 0 ≤ t) (hm : Centered μ) :
    HasSum (fun k => pois t k * S.site μ k) (S.ψ t μ) := by
  rw [ψ,pois_expect]
  have hh := ((pois_mean t).summable.mul_right (Real.log S.upper))
  exact (Summable.of_nonneg_of_le (fun k => mul_nonneg (pois_nonneg ht k) (S.site_nonneg μ k))
    (fun k => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.site_upper hm k) (pois_nonneg ht k)) hh).hasSum

theorem site_zero (μ : Law L) : S.site μ 0 = 0 := by
  have he (z : Children L 0) : S.norm z = 1 := by
    rw [show z = (fun _ => origin L) by funext i; exact Fin.elim0 i, S.norm_origin]
  simp [site,he]

theorem ψ_support (ht : 0 ≤ t) (hm : Centered μ) (hn : Centered ν)
    (ho : Refines μ ν ∨ Refines ν μ) :
    t * (S.coupling (S.bpLaw ht hm) ν - S.coupling (S.bpLaw ht hm) μ) ≤ S.ψ t ν - S.ψ t μ := by
  have hl := ((S.marginal_sum ht hm ν).sub (S.marginal_sum ht hm μ)).mul_left t
  have hr := (hasSum_nat_add_iff' 1).mpr ((S.site_sum ht hn).sub (S.site_sum ht hm))
  simp only [Finset.sum_range_one,site_zero,mul_zero,sub_self,sub_zero] at hr
  rw [← hl.tsum_eq,← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro k
  have he : pois t (k+1) * ((k+1 : ℕ) : ℝ) = t * pois t k := by
    unfold pois
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := mul_le_mul_of_nonneg_left (S.site_support hm hn ho k) (pois_nonneg ht (k+1))
  rw [← mul_assoc,he] at h
  linarith

theorem ascent (ht : 0 ≤ t) (hm : Centered μ)
    (ho : Refines μ (S.bpLaw ht hm) ∨ Refines (S.bpLaw ht hm) μ) :
    S.Φ t μ ≤ S.Φ t (S.bpLaw ht hm) := by
  have h := S.ψ_support ht hm (S.bp_centered ht hm) ho
  rw [S.coupling_comm _ μ] at h
  have he := mul_le_mul_of_nonneg_left (S.ordered_square ho) ht
  unfold Φ
  linarith

end Astra.Sym

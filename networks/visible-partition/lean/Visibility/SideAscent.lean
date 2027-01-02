module
public import Visibility.SideFunctional

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {k : ℕ} {t : ℝ} {μ ν : Law L}

theorem mixed_diff (t : ℝ) {m p : Fin k → Law L} {a b : Law L} (hm : ∀ i, Astra.Refines (m i) (p i))
    (ha : Astra.Refines a b) :
    W.testedMean M t m b - W.testedMean M t m a ≤ W.testedMean M t p b - W.testedMean M t p a := by
  have he (z : Children L k) :
      M.test t (W.test (fun u => M.probe b u - M.probe a u)) z =
        M.test t (W.test (M.probe b)) z - M.test t (W.test (M.probe a)) z := by
    simp only [SBM.test,test,mul_sub,Finset.sum_sub_distrib]
  have h := M.test_order hm t (W.preserves (M.probe_diff_supported ha))
  simp only [he, integral_sub (compact_int (M.test_cont t (W.test_cont (M.probe_cont b))))
    (compact_int (M.test_cont t (W.test_cont (M.probe_cont a))))] at h
  exact h

theorem mixed_step (t : ℝ) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ)
    {s : Finset (Fin (k+1))} {i : Fin (k+1)} (hi : i ∉ s) :
    W.marginalSite M t μ ν k - W.marginalSite M t μ μ k ≤
      W.mixedSite M t (mixChild (fun _ => μ) (fun _ => ν) (insert i s)) -
      W.mixedSite M t (mixChild (fun _ => μ) (fun _ => ν) s) := by
  let mix := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have hr : mix (insert i s) ∘ i.succAbove = mix s ∘ i.succAbove := child_rest _ _ _ _
  have hj : mix (insert i s) i = ν := by simp [mix,mixChild]
  have hj' : mix s i = μ := by simp [mix,mixChild,hi]
  have hc : M.HasPrior (mix (insert i s) i) := hj.symm ▸ hn
  have hc' : M.HasPrior (mix s i) := hj'.symm ▸ hm
  change _ ≤ W.mixedSite M t (mix (insert i s)) - W.mixedSite M t (mix s)
  rw [W.mixed_insert M t _ i hc,W.mixed_insert M t _ i hc',hr,hj,hj',add_sub_add_left_eq_sub]
  rcases ho with h | h
  · apply W.mixed_diff M t _ h
    intro j
    simp only [mix,Function.comp_apply,mixChild]
    split
    · exact h
    · exact Astra.Refines.refl _
  · have hr' (j) : Astra.Refines ((mix s ∘ i.succAbove) j) μ := by
      simp only [mix,Function.comp_apply,mixChild]
      split
      · exact h
      · exact Astra.Refines.refl _
    have he := W.mixed_diff M t (p := fun _ => μ) hr' h
    unfold marginalSite
    linarith

theorem site_support (t : ℝ) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ)
    (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (W.marginalSite M t μ ν k - W.marginalSite M t μ μ k) ≤
      W.site M t ν (k+1) - W.site M t μ (k+1) := by
  let m := mixChild (fun _ : Fin (k+1) => μ) (fun _ => ν)
  have h (s : Finset (Fin (k+1))) :
      (s.card : ℝ) * (W.marginalSite M t μ ν k - W.marginalSite M t μ μ k) ≤
        W.mixedSite M t (m s) - W.site M t μ (k+1) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show m ∅ = fun _ => μ by funext; simp [m,mixChild]]
      have he : W.mixedSite M t (fun _ : Fin (k+1) => μ) = W.site M t μ (k+1) := rfl
      simp [he]
    | @insert i s hi ih =>
      have he := W.mixed_step M t hm hn ho hi
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      unfold m at *
      linarith
  have he := h Finset.univ
  rw [show m Finset.univ = fun _ => ν by funext; simp [m,mixChild],
    Finset.card_univ,Fintype.card_fin] at he
  exact he

theorem psi_support (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ) :
    t * (M.coupling (W.update M ht hm) ν - M.coupling (W.update M ht hm) μ) ≤ W.psi M t ν - W.psi M t μ := by
  have hl := ((W.marginal_sum M ht hm ν).sub (W.marginal_sum M ht hm μ)).mul_left t
  have hr := (hasSum_nat_add_iff' 1).mpr ((W.site_sum M ht ν).sub (W.site_sum M ht μ))
  simp only [Finset.sum_range_one,W.site_zero M t ν μ,sub_self,sub_zero] at hr
  rw [← hl.tsum_eq,← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro k
  have he : pois t (k+1) * ((k+1 : ℕ) : ℝ) = t * pois t k := by
    unfold pois
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := mul_le_mul_of_nonneg_left (W.site_support M t hm hn ho k) (pois_nonneg ht (k+1))
  rw [← mul_assoc,he] at h
  linarith

theorem ascent (ht : 0 ≤ t) (hm : M.HasPrior μ)
    (ho : Astra.Refines μ (W.update M ht hm) ∨ Astra.Refines (W.update M ht hm) μ) :
    W.potential M t μ ≤ W.potential M t (W.update M ht hm) := by
  have h := W.psi_support M ht hm (W.update_prior M ht hm) ho
  rw [M.coupling_comm _ μ] at h
  have he := mul_le_mul_of_nonneg_left (M.ordered_square ho) ht
  simp only [potential,SBM.H_coupling]
  linarith

end Side
end Visibility

module
public import Visibility.Compact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ} {k : ℕ} {μ ν : Law L}

theorem star_insert (i : Fin (k+1)) (a : L) (u : Msg L) (v : Children L k) :
    M.star t a (insertChild i u v) = M.star t a v * M.field a u := by
  unfold star insertChild
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem test_linear (t : ℝ) (c : L → ℝ) (i : Fin (k+1)) (v : Children L k) (u : Msg L) :
    linearTest (fun b => ∑ a, c a * M.star t a v * M.kernel a b) u =
      M.test t (linearTest c) (insertChild i u v) := by
  have he (a : L) : ∑ b, c a * M.star t a v * M.kernel a b * u.val b =
      c a * M.star t a v * M.field a u := by
    simp only [mul_assoc,← Finset.mul_sum]
    rfl
  unfold linearTest test
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [he,mul_left_comm,root_weight,star_insert,mul_assoc]

theorem test_supported (t : ℝ) {f : Msg L → ℝ} (hf : Supported f)
    (i : Fin (k+1)) (v : Children L k) :
    Supported (fun u => M.test t f (insertChild i u v)) := by
  constructor
  · have hc : Continuous (fun u : Msg L => insertChild i u v) := by
      apply continuous_pi
      intro j
      refine Fin.succAboveCases i ?_ (fun a => ?_) j
      · simp only [insertChild,Fin.insertNth_apply_same]
        exact continuous_id
      · simp only [insertChild,Fin.insertNth_apply_succAbove]
        exact continuous_const
    exact (M.test_cont t hf.1).comp hc
  · intro u
    obtain ⟨c,he,hle⟩ := hf.2 (M.root t (insertChild i u v))
    refine ⟨fun b => ∑ a, c a * M.star t a v * M.kernel a b,?_,?_⟩
    · rw [M.test_linear,test,he]; rfl
    · intro z
      rw [M.test_linear]
      exact mul_le_mul_of_nonneg_left (hle _) (M.mass_pos _ _).le

theorem test_order {m p : Fin k → Law L} (hm : ∀ i, Astra.Refines (m i) (p i))
    (t : ℝ) {f : Msg L → ℝ} (hf : Supported f) :
    (∫ z, M.test t f z ∂independent m) ≤ ∫ z, M.test t f z ∂independent p := by
  cases k with
  | zero => rw [show m = p by funext i; exact Fin.elim0 i]
  | succ _ => exact tensor_order hm (M.test_cont t hf.1) (M.test_supported t hf)

theorem bp_mono (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (h : Astra.Refines μ ν) :
    Astra.Refines (M.updateLaw ht hm) (M.updateLaw ht hn) := by
  intro f hf
  have hl := (M.series ht hm hf.1).sum
  have hr := (M.series ht hn hf.1).sum
  change (∫ u, f u ∂M.BP t μ) ≤ ∫ u, f u ∂M.BP t ν
  rw [← hl.tsum_eq,← hr.tsum_eq]
  exact hl.summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (M.test_order (m := fun _ : Fin k => μ) (p := fun _ => ν) (fun _ => h) t hf)
    (pois_nonneg ht k)) hr.summable

theorem blind_le (hm : M.HasPrior μ) : Astra.Refines M.blind μ := by
  intro f hf
  obtain ⟨c,he,hle⟩ := hf.2 M.centre
  change (∫ u, f u ∂Measure.dirac M.centre) ≤ _
  rw [integral_dirac,← he,← M.linear_mean hm]
  exact integral_mono (compact_int (linear_cont c)) (compact_int hf.1) hle

/-- Compactness and monotone iteration from the prior produce an actual fixed
point. The iterates are not assumed to maximize the Bethe potential. -/
theorem fixed_exists (ht : 0 ≤ t) : ∃ μ : Law L, M.Fixed t μ := by
  let T := M.iterateBP ht
  let x : M.Domain := ⟨M.blind,M.blind_prior⟩
  let a := fun n : ℕ => T^[n] x
  have hs (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hd (n) : Astra.Refines (a n).val (a (n+1)).val := by
    induction n with
    | zero => exact M.blind_le (a 1).property
    | succ n ih =>
      rw [hs (n+1)]
      conv_lhs => rw [hs n]
      exact M.bp_mono ht (a n).property (a (n+1)).property ih
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y := (U.map a).lim
  have hy : Tendsto a (U : Filter ℕ) (𝓝 y) := (U.map a).le_nhds_lim
  have hy' : Tendsto (fun n => a (n+1)) (U : Filter ℕ) (𝓝 (T y)) := by
    simp only [hs]
    exact (M.bp_continuous ht).continuousAt.tendsto.comp hy
  have eq (f : Msg L → ℝ) (hf : Supported f) :
      ∫ v, f v ∂y.val.toMeasure = ∫ v, f v ∂(T y).val.toMeasure := by
    let g := fun m : M.Domain => ∫ v, f v ∂m.val.toMeasure
    have hg : Continuous g := (law_cont hf.1).comp continuous_subtype_val
    exact mono_obs_limit (f := g ∘ a) (Ultrafilter.of_le atTop)
      (hg.continuousAt.tendsto.comp hy) (hg.continuousAt.tendsto.comp hy')
      (.inl (fun n => hd n f hf))
  have hfix : T y = y := Subtype.ext (Astra.Refines.antisymm
    (fun f hf => (eq f hf).ge) (fun f hf => (eq f hf).le))
  exact ⟨y.val,(M.iter_eq_iff ht _).mp hfix⟩

theorem attained (ht : 0 ≤ t) : ∃ μ : Law L, M.Maximizes t μ := by
  obtain ⟨μ,hμ⟩ := M.fixed_exists ht
  exact (M.values_compact ht).sSup_mem ⟨M.potential t μ,μ,hμ,rfl⟩

theorem maximizers_compact (ht : 0 ≤ t) : IsCompact {μ : Law L | M.Maximizes t μ} :=
  (M.fixed_compact ht).inter_right (isClosed_eq (M.potential_cont ht) continuous_const)

theorem H_max_attained (ht : 0 ≤ t) :
    ∃ μ : Law L, M.Maximizes t μ ∧ ∀ ν, M.Maximizes t ν → M.H ν ≤ M.H μ :=
  (M.maximizers_compact ht).exists_isMaxOn (M.attained ht) M.H_cont.continuousOn

theorem H_min_attained (ht : 0 ≤ t) :
    ∃ μ : Law L, M.Maximizes t μ ∧ ∀ ν, M.Maximizes t ν → M.H μ ≤ M.H ν :=
  (M.maximizers_compact ht).exists_isMinOn (M.attained ht) M.H_cont.continuousOn

end SBM
end Visibility

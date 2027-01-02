module
public import Visibility.Profile

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)

theorem pair_cont : Continuous (fun p : M.Domain × M.Domain => M.pair p.1 p.2) := by
  let f := fun z : Msg L × Msg L => Λ (M.link z.1 z.2)
  have he (p : M.Domain × M.Domain) : M.pair p.1 p.2 =
      ∫ z, f z ∂(p.1.val.prod p.2.val).toMeasure := by
    unfold pair coupling probe
    rw [← integral_prod f (μ := p.1.val.toMeasure)
      (ν := p.2.val.toMeasure) (compact_int M.lambda_link_cont)]
    rfl
  simp only [funext he]
  exact (law_cont M.lambda_link_cont).comp (ProbabilityMeasure.continuous_prod.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

def spread := M.pair M.top M.top - M.pair M.bottom M.bottom

theorem pair_lower (x y : M.Domain) : M.pair M.bottom M.bottom ≤ M.pair x y :=
  (M.pair_mono (M.bot_le x) _).trans (M.pair_mono' _ (M.bot_le y))

theorem pair_upper (x y : M.Domain) : M.pair x y ≤ M.pair M.top M.top :=
  (M.pair_mono (M.le_full x) _).trans (M.pair_mono' _ (M.le_full y))

end SBM

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

def lower (ht : 0 ≤ t) (b : M.Domain) (hb : M.Fixed t b.val) : Chain M where
  low := M.bottom
  seed := b
  T := M.iterateBP ht
  mono := M.bp_increasing ht
  cont := M.bp_continuous ht
  init := M.bot_le _
  sub := M.bot_le _
  sup := ((M.iter_eq_iff ht _).mpr hb).le

namespace Chain
variable (C : Chain M) (w : ℕ)

def flux (z : ℤ) :=
  (∑ i ∈ Finset.range w, M.pair (C.profile w (z-w+i)) (C.profile w (z+i))) +
    M.pair C.seed (C.profile w (z+w))

theorem flux_start : C.flux w (-w) = (w+1:ℝ) * M.pair C.seed C.seed := by
  have h (i : ℕ) (hi : i ∈ Finset.range w) :
      M.pair (C.profile w (-(w:ℤ)-w+i)) (C.profile w (-(w:ℤ)+i)) =
      M.pair C.seed C.seed := by
    have := Finset.mem_range.mp hi
    rw [C.boundary w (by omega : -(w:ℤ)-w+i ≤ 0),C.boundary w (by omega : -(w:ℤ)+i ≤ 0)]
  rw [flux,Finset.sum_congr rfl h,C.boundary w (by omega : -(w:ℤ)+w ≤ 0)]
  simp [add_mul]

theorem flux_diff (z : ℤ) :
    M.pair (C.profile w z) (C.profile w (z-w)) -
      M.pair (C.profile w z) (C.profile w (z+w+1)) ≤ C.flux w z - C.flux w (z+1) := by
  let f := fun i : ℕ => M.pair (C.profile w (z-w+i)) (C.profile w (z+i))
  have h := Finset.sum_range_sub' f w
  rw [Finset.sum_sub_distrib] at h
  have hstep (i : ℕ) : f (i+1) = M.pair (C.profile w (z+1-w+i)) (C.profile w (z+1+i)) := by
    unfold f
    rw [show z-w+((i+1:ℕ):ℤ) = z+1-w+i by omega,
      show z+((i+1:ℕ):ℤ) = z+1+i by omega]
  have hw : f w = M.pair (C.profile w z) (C.profile w (z+w)) := by
    simp [f]
  have h0 : f 0 = M.pair (C.profile w z) (C.profile w (z-w)) := by
    simp only [f,Nat.cast_zero,add_zero,M.pair_comm (C.profile w z)]
  simp only [hstep,hw,h0] at h
  have hp := M.pair_mixed (C.below_seed w z)
    (C.profile_anti w (show z+w ≤ z+w+1 by omega))
  unfold flux
  rw [show z+1+(w:ℤ) = z+w+1 by omega]
  unfold f at h
  linarith

theorem flux_end : Tendsto (C.flux w) atTop
    (𝓝 ((w:ℝ)*M.pair (C.tail w) (C.tail w) + M.pair C.seed (C.tail w))) := by
  have h (a : ℤ) : Tendsto (fun z => C.profile w (z+a)) atTop (𝓝 (C.tail w)) :=
    (C.tail_limit w).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hi (i : ℕ) : Tendsto
      (fun z => M.pair (C.profile w (z-w+i)) (C.profile w (z+i))) atTop
      (𝓝 (M.pair (C.tail w) (C.tail w))) := by
    simp only [sub_eq_add_neg,add_assoc]
    exact M.pair_cont.continuousAt.tendsto.comp ((h (-(w:ℤ)+i)).prodMk_nhds (h i))
  have hs := tendsto_finsetSum (Finset.range w) (fun i _ => hi i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact hs.add (M.pair_cont.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := C.seed)).prodMk_nhds (h w)))

theorem smooth_seed : smooth M w (C.profile w) (-w) = C.seed := by
  have h (i : Step w) : C.profile w (-(w:ℤ) + shift i) = C.seed := by
    apply C.boundary
    cases i with
    | none => simp [shift]
    | some i =>
      rcases i with ⟨b,j⟩
      cases b <;> simp only [shift] <;> omega
  rw [smooth,funext h,M.pool_const]

theorem shift_est (ht : 0 ≤ t) (hc : C.T = M.iterateBP ht) (z : ℤ) :
    (2*w+1:ℝ) * (M.psi t (smooth M w (C.profile w) z).val -
      M.psi t (smooth M w (C.profile w) (z+1)).val) ≤
    t * (C.flux w z - C.flux w (z+1)) := by
  let x := smooth M w (C.profile w)
  have ho : x (z+1) ≤ x z := smooth_anti M w (C.profile_anti w) (by omega : z ≤ z+1)
  have hb : M.iterateBP ht (x z) ≤ C.profile w z := by
    rw [← hc]
    rcases le_or_gt z 0 with h | h
    · rw [C.boundary w h]
      have he := smooth_mono M w (show C.profile w ≤ fun _ => C.seed from C.below_seed w) z
      rw [smooth_const] at he
      exact (C.mono he).trans C.sup
    · exact (C.inside w h).le
  have hs := M.psi_support ht (x z).property (x (z+1)).property (.inr ho)
  change t * (M.pair (M.iterateBP ht (x z)) (x (z+1)) -
    M.pair (M.iterateBP ht (x z)) (x z)) ≤ _ at hs
  have hm := mul_le_mul_of_nonneg_left (M.pair_mixed hb ho) ht
  have h₁ : M.psi t (x z).val - M.psi t (x (z+1)).val ≤
      t * (M.pair (C.profile w z) (x z) - M.pair (C.profile w z) (x (z+1))) := by
    linarith
  unfold x at h₁
  rw [pair_smooth,pair_smooth,← sub_div,block_shift,← mul_div_assoc] at h₁
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : 0 < (2*w+1:ℝ))).mp h₁).trans
    (mul_le_mul_of_nonneg_left (C.flux_diff w z) ht)

end Chain
end Spatial
end Visibility

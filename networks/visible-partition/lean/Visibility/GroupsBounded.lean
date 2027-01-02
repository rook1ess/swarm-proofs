module
public import Visibility.ClockStability
public import Visibility.CanonicalPartitions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

set_option linter.unusedSectionVars false

namespace Walk
open scoped SBM
open MeasureTheory Real ReplicaMetric Leaf Ordered MarkFlow
variable {L Y J : Type*} [Fintype L] [Nonempty L] [DecidableEq L] [Fintype Y] [Fintype J]
  (M : SBM L) (W : Side L Y) (H : Side L J) {t z : ℝ} {μ ν : Law L}

/-- Support inequality for the potential with exact Poisson marks. -/
theorem clock_support (ht : 0 ≤ t) (hz : 0 ≤ z) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (ho : Astra.Refines μ ν ∨ Astra.Refines ν μ) :
    t*(M.coupling (clockBP M W H ht hm z) ν - M.coupling (clockBP M W H ht hm z) μ) ≤
      (pulsePotential M W H t hz ν + t*M.H ν) - (pulsePotential M W H t hz μ + t*M.H μ) := by
  have hc (ξ : Law L) : Continuous (fun η : Law L => M.coupling η ξ) :=
    law_cont (M.probe_cont ξ)
  have hl := clock_bp_limit M W H ht hm 1 hz
  have h₁ := (((hc ν).continuousAt.tendsto.comp hl).sub
    ((hc μ).continuousAt.tendsto.comp hl)).const_mul t
  have h₂ := ((pulse_potential_tends M W H 1 ht hz (tendsto_const_nhds (x := ν))).add_const
    (t*M.H ν)).sub ((pulse_potential_tends M W H 1 ht hz (tendsto_const_nhds (x := μ))).add_const
    (t*M.H μ))
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun p => ?_)
  have h := (augmented W H 1 z p).psi_support M ht hm hn ho
  simp only [Function.comp_apply,Side.potential,sub_add_cancel]
  exact h

theorem clock_ascent (ht : 0 ≤ t) (hz : 0 ≤ z) {x : M.Domain}
    (ho : x ≤ clock M W H ht z x) :
    pulsePotential M W H t hz x.val ≤ pulsePotential M W H t hz (clock M W H ht z x).val := by
  have h := clock_support M W H ht hz x.property (clock M W H ht z x).property (.inl ho)
  have hs := M.ordered_square (.inl ho)
  change t*(M.coupling (clock M W H ht z x).val (clock M W H ht z x).val -
    M.coupling (clock M W H ht z x).val x.val) ≤ _ at h
  rw [M.coupling_comm _ x.val] at h
  rw [M.H_coupling,M.H_coupling] at h
  have he := mul_le_mul_of_nonneg_left hs ht
  linarith

theorem clock_potential_cont (ht : 0 ≤ t) (hz : 0 ≤ z) :
    Continuous (pulsePotential M W H t hz) := by
  let g := fun x : Law L => ((⟨t,ht,le_rfl⟩ : Set.Icc (0:ℝ) t),x)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hf := Side.bp_family M (F := fun _ : Law L => pulseCost W H hz) continuous_const hg
  exact (M.potential_cont ht).add hf

theorem clock_mono (ht : 0 ≤ t) (hz : 0 ≤ z) : Monotone (clock M W H ht z) :=
  fun x y h => pulse_order W H hz (M.bp_mono ht x.property y.property h)

/-- A law below its marked update lies below a steady law of at least its value. -/
theorem clock_above (ht : 0 ≤ t) (hz : 0 ≤ z) {x : M.Domain} (hx : x ≤ clock M W H ht z x) :
    ∃ y, clock M W H ht z y = y ∧ x ≤ y ∧
      pulsePotential M W H t hz x.val ≤ pulsePotential M W H t hz y.val := by
  let a := fun n : ℕ => (clock M W H ht z)^[n] x
  have hs (n : ℕ) : a (n+1) = clock M W H ht z (a n) := Function.iterate_succ_apply' _ _ _
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [hs (n+1)]
      exact (hs n).le.trans (clock_mono M W H ht hz ih)
  obtain ⟨y,hy,h⟩ := compact_increasing ha
  refine ⟨y,?_,h 0,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((clock_continuous M W H ht hz).continuousAt.tendsto.comp hy)
      (hy.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun n => (hs n).symm)
  · have hc : Monotone (fun n => pulsePotential M W H t hz (a n).val) := by
      apply monotone_nat_of_le_succ
      intro n
      have h' := ha (Nat.le_succ n)
      rw [hs] at h' ⊢
      exact clock_ascent M W H ht hz h'
    have hlim := (clock_potential_cont M W H ht hz).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hy)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => hc (Nat.zero_le n))

/-- Few marks change the update little, uniformly over all inputs. -/
theorem pulse_small (hz : 0 ≤ z) (μ : Law L) (f : C(Msg L,ℝ)) :
    |Visibility.Star.eval f (pulse W H μ z) - Visibility.Star.eval f (W.fuse μ)| ≤
      2*‖f‖*(1-exp (-z)) := by
  have hs := pulse_series W H μ f hz
  have hp := (pois_total z).mul_right (Visibility.Star.eval f (W.fuse μ))
  rw [one_mul] at hp
  have hd := hs.sub hp
  have hb := ((pois_total z).sub (hasSum_ite_eq 0 (exp (-z)))).mul_right (2*‖f‖)
  rw [← hd.tsum_eq,← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hb fun k => ?_).trans_eq (mul_comm _ _)
  have hm (ξ : Law L) : |Visibility.Star.eval f ξ| ≤ ‖f‖ := ReplicaMetric.eval_absolute _ _
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp [pulse_terms_zero,pois]
  · rw [ite_eq_right h.ne',sub_zero,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (pois_nonneg hz _)]
    apply mul_le_mul_of_nonneg_left _ (pois_nonneg hz _)
    exact (abs_sub _ _).trans ((add_le_add (hm _) (hm _)).trans_eq (by ring))

/-- Marks only add information. -/
theorem pulse_above (hz : 0 ≤ z) (μ : Law L) : Astra.Refines μ (pulse W H μ z) := by
  intro F hF
  let f : C(Msg L,ℝ) := ⟨F,hF.1⟩
  have hs := pulse_series W H μ f hz
  have hp := (pois_total z).mul_right (Visibility.Star.eval f μ)
  rw [one_mul] at hp
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left
    ((program W H k).fuse_ge μ F hF) (pois_nonneg hz k)) hp hs

/-- The price of a mark of small mass is small. -/
theorem empty_price : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℝ) (hz : 0 ≤ z),
    ‖pulseCost (Side.empty L) H hz‖ ≤ B*z := by
  obtain ⟨B,hB,h⟩ := bound_exists H
  refine ⟨B,hB,fun z hz => (ContinuousMap.norm_le _ (mul_nonneg hB hz)).mpr fun u => ?_⟩
  have h₁ := charge_lip (state u) (Side.empty L) H h le_rfl hz
  have h₂ : poissonAverage (charges (state u) (Side.empty L) H) 0 = 0 := by
    have h₃ := congrArg (fun f : C(Msg L,ℝ) => f u) (pulse_price_initial (Side.empty L) H)
    refine h₃.trans ?_
    change (Side.empty L).cost u = 0
    rw [Side.cost_formula]
    simp only [Side.ratio,Side.empty_weight]
    simp [Side.empty,uniform]
  rw [h₂,sub_zero,sub_zero] at h₁
  exact h₁

theorem recursion_value (ht : 0 ≤ t) (hm : M.HasPrior μ) (f : C(Msg L,ℝ)) :
    |M.bpValue t μ f| ≤ ‖f‖ := by
  rw [M.bpValue_eq ht hm f]
  exact ReplicaMetric.eval_absolute f (M.updateLaw ht hm)

theorem noisy_reveals : reveals (noisy : Side L L) := fun f hf u => by
  have := gain_nonnegative noisy u hf
  linarith

/-- The path minors of a maximizing law are bounded when it is the only one. -/
theorem unique_bounded (ht : 0 < t) {a : M.Domain} (ha : M.Maximizes t a.val)
    (hu : ∀ b : M.Domain, M.Maximizes t b.val → b = a) : Bounded M t a.val := by
  let E : Side L Unit := Side.empty L
  let N : Side L L := noisy
  have hf : M.iterateBP ht.le a = a := (M.iter_eq_iff ht.le a).mpr ha.1
  have h₀ (x : M.Domain) : clock M E N ht.le 0 x = M.iterateBP ht.le x := by
    apply Subtype.ext
    change pulse E N (M.iterateBP ht.le x).val 0 = _
    rw [pulse_zero]
    exact Side.empty_fuse _
  have hp (z : ℝ) (hz : 0 ≤ z) : ∃ y, clock M E N ht.le z y = y ∧ a ≤ y ∧
      pulsePotential M E N t hz a.val ≤ pulsePotential M E N t hz y.val := by
    apply clock_above
    change Astra.Refines a.val (pulse E N (M.iterateBP ht.le a).val z)
    rw [hf]
    exact pulse_above E N hz _
  let P : ℝ → M.Domain := fun z => if h : 0 ≤ z then (hp z h).choose else a
  have hP (z : ℝ) (hz : 0 ≤ z) : clock M E N ht.le z (P z) = P z ∧ a ≤ P z ∧
      pulsePotential M E N t hz a.val ≤ pulsePotential M E N t hz (P z).val := by
    have he : P z = (hp z hz).choose := dite_eq_left hz
    rw [he]
    exact (hp z hz).choose_spec
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let y := (U.map P).lim
  have hy : Tendsto P U (𝓝 y) := (U.map P).le_nhds_lim
  have hz : ∀ᶠ z in (U : Filter ℝ), 0 < z := hU self_mem_nhdsWithin
  have hi : Tendsto (fun z : ℝ => z) (U : Filter ℝ) (𝓝 0) :=
    (tendsto_id.mono_right nhdsWithin_le_nhds).mono_left hU
  have hfix : M.Fixed t y.val := by
    apply (M.iter_eq_iff ht.le y).mp
    apply Subtype.ext
    apply Visibility.Star.ext_law
    intro f
    have h₁ : Tendsto (fun z => Visibility.Star.eval f (P z).val) U (𝓝 (Visibility.Star.eval f y.val)) :=
      (Visibility.Star.eval_cont f).continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hy)
    have h₂ : Tendsto (fun z => Visibility.Star.eval f (M.iterateBP ht.le (P z)).val) U
        (𝓝 (Visibility.Star.eval f (M.iterateBP ht.le y).val)) :=
      (Visibility.Star.eval_cont f).continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp
          ((M.bp_continuous ht.le).continuousAt.tendsto.comp hy))
    have h₃ : Tendsto (fun z : ℝ => 2*‖f‖*(1-exp (-z))) U (𝓝 0) := by
      have hc : Continuous fun z : ℝ => 2*‖f‖*(1-exp (-z)) := by fun_prop
      have := hc.tendsto 0
      simp only [neg_zero,exp_zero,sub_self,mul_zero] at this
      exact this.comp hi
    have h₄ := h₁.sub h₂
    have h₅ : Tendsto (fun z => Visibility.Star.eval f (P z).val -
        Visibility.Star.eval f (M.iterateBP ht.le (P z)).val) U (𝓝 0) := by
      apply squeeze_zero_norm' _ h₃
      filter_upwards [hz] with z hz
      have h := pulse_small E N hz.le (M.iterateBP ht.le (P z)).val f
      have h' : pulse E N (M.iterateBP ht.le (P z)).val z = (P z).val :=
        congrArg Subtype.val (hP z hz.le).1
      rw [h'] at h
      rwa [show E.fuse (M.iterateBP ht.le (P z)).val = _ from Side.empty_fuse _] at h
    exact (sub_eq_zero.mp (tendsto_nhds_unique h₄ h₅)).symm
  have hval : M.potential t a.val ≤ M.potential t y.val := by
    obtain ⟨B,hB,hc⟩ := empty_price (L := L) N
    have h₁ : Tendsto (fun z => M.potential t (P z).val + 2*(B*z)) U (𝓝 (M.potential t y.val + 2*(B*0))) :=
      ((M.potential_cont ht.le).continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hy)).add
        ((hi.const_mul B).const_mul 2)
    rw [mul_zero,mul_zero,add_zero] at h₁
    apply ge_of_tendsto h₁
    filter_upwards [hz] with z hz
    have h := (hP z hz.le).2.2
    unfold pulsePotential at h
    have ha := (recursion_value M ht.le a.property (pulseCost E N hz.le)).trans (hc z hz.le)
    have hb := (recursion_value M ht.le (P z).property (pulseCost E N hz.le)).trans (hc z hz.le)
    rw [abs_le] at ha hb
    linarith [ha.1,hb.2]
  have he : y = a := hu y ⟨hfix,le_antisymm (M.fixed_le ht.le hfix) (ha.2 ▸ hval)⟩
  rw [he] at hy
  exact clock_right_bounded M E N ht.le le_rfl noisy_reveals ((h₀ a).trans hf) hy
    (hz.mono fun z hz => ⟨hz,(hP z hz.le).1,(hP z hz.le).2.1⟩)

end Walk
end Visibility

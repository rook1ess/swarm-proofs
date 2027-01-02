module
public import Visibility.ModeProfile
public import Visibility.ShortCycles

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- With an arbitrary degree profile, a nonzero eigenfunction of B diag(p)
above this explicit sufficient bound cannot vanish in a maximizing BP law. -/
theorem spectral_energy (ht : 0 < t) {a : M.Domain} (ha : M.Maximizes t a.val)
    {f : L → ℝ} (hf : f ≠ 0) {e D : ℝ} (he : M.Eigen f e) (hD : ∀ i, M.degree i ≤ D)
    (hp : 0 < D) (hk : D < t*e^2) : 0 < energy f a.val := by
  by_contra! h
  have h0 := le_antisymm h (energy_nonneg _ _)
  have hte := hp.trans hk
  have he' : e ≠ 0 := fun h => by simp [h] at hte
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_one hte).mpr hk)
  have hq0 := (div_pos hp hte).trans hq
  let r : Portion := ⟨q,hq0.le,hq'.le⟩
  let C := Spatial.upper ht.le a ha r
  have htail : C.tail 1 = a := Spatial.upper_tail ht ha hq' 1
  have hlim : Tendsto (C.profile 1) atTop (𝓝 a) := htail ▸ C.tail_limit 1
  let u := fun z => energy f (C.profile 1 z).val
  have hpos : ∀ z, 0 < u z :=
    C.profile_pos f r ht rfl he he' hD h0 (M.full_energy f hf) hq0
  have hu : Antitone u := fun _ _ hij => energy_mono _ (C.profile_anti 1 hij)
  have hl : Tendsto u atTop (𝓝 0) := by
    rw [← h0]
    exact (energy_cont _).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hlim)
  let c := e / D
  let x := C.input 1 r (C.profile 1)
  have hx : Tendsto x atTop (𝓝 a) := by
    have h' : Tendsto x atTop (𝓝 (M.blend r a a)) :=
      (M.blend_cont r a).continuousAt.tendsto.comp (Spatial.smooth_lim M 1 hlim)
    rwa [M.blend_self] at h'
  let G := fun y : M.Domain => (2*c*t*e - c^2*(t*D +
    t^2*(M.traceEnergy y.val - M.traceEnergy a.val))) * r.val
  have hg : Continuous G := by
    have hc : Continuous (fun y : M.Domain => M.traceEnergy y.val) :=
      M.trace_cont.comp continuous_subtype_val
    unfold G
    fun_prop
  have hv : 1 < G a := by
    have h' : D < r.val * (t*e^2) := (div_lt_iff₀ hte).mp hq
    unfold G c
    rw [sub_self,mul_zero,add_zero]
    field_simp
    linarith
  apply no_concave_tail u hu hl
  filter_upwards [(hg.continuousAt.tendsto.comp hx).eventually_const_lt hv,
    eventually_gt_atTop (0:ℤ)] with z hz hz'
  have hb := M.growth f ht.le he hD h0 (x z).property (C.input_above r z) c
  have hi : M.iterateBP ht.le (x z) = C.profile 1 z := C.inside 1 hz'
  change (2*c*t*e - c^2*(t*D+t^2*(M.traceEnergy (x z).val - M.traceEnergy a.val))) *
    energy f (x z).val ≤ energy f (M.iterateBP ht.le (x z)).val at hb
  rw [hi] at hb
  have hxu : energy f (x z).val = r.val * ((u z + (u (z+1) + u (z-1)))/3) :=
    C.input_energy f r h0 z
  rw [hxu,← mul_assoc] at hb
  change G (x z) * ((u z + (u (z+1) + u (z-1)))/3) ≤ u z at hb
  have ht' := (lt_mul_of_one_lt_left (by linarith [hpos z,hpos (z+1),hpos (z-1)] :
    0 < (u z + (u (z+1) + u (z-1)))/3) hz).trans_le hb
  linarith

end SBM

namespace Critical
open MeasureTheory

theorem eigen : model.Eigen sign (1/2) := by
  intro i
  rw [Fintype.sum_bool,half,half]
  cases i <;> norm_num [model,sign]

theorem above {t : ℝ} (ht : 4 < t) : ¬ (model.leftRel t).r true false := by
  have hp : 0 < t := by linarith
  have hh := model.spectral_energy hp (model.left_max hp)
    (show sign ≠ 0 from fun h => by simpa [sign] using congrFun h true)
    eigen (D := 1) (fun i => (degree_one i).le) zero_lt_one (by linarith)
  intro hc
  have hz : NullDir (model.leftLaw t).val sign := by
    intro u hu
    have he := hc u hu
    rw [(fields u).1,(fields u).2] at he
    simp only [linearTest,Fintype.sum_bool,sign,Bool.false_eq_true,↓reduceIte]
    linarith
  exact hh.ne' ((kills_iff (linear_cont sign)).mp hz)

theorem split_four : 4 ∈ Splits model.leftRel ∧ 4 ∈ Splits model.nowRel := by
  have hs : 4 ∈ Splits model.leftRel := by
    refine ⟨by norm_num,fun s u hs hst htu he => above htu ?_⟩
    have h : (model.leftRel 4).r true false :=
      critical_same (model.left_max (by norm_num : (0:ℝ)<4)).1 _ _
    rw [← he]
    exact model.left_refines s 4 hs hst _ _ h
  exact ⟨hs,model.same_splits ▸ hs⟩

end Critical
end Visibility

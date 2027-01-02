module

public import Astra.WeakSignal
public import Astra.DensityOrder

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

/-- A KS gap uniform for sufficiently weak signal. -/
theorem uniform_ks (hq : 5 ≤ Fintype.card L) :
    ∃ η : ℝ, 0 < η ∧ ∀ S : Sym L, S.r*qreal L ≤ 1/(32*(2+qreal L/2)) →
      S.normalized ≤ 1-η := by
  have hq' : 5 ≤ qreal L := by unfold qreal; exact_mod_cast hq
  have hp := qpos L
  obtain ⟨d,hd,hx⟩ := weak_instability hq'
  obtain ⟨ε,he,hb⟩ := exists_between
    (show 0 < min (1/4:ℝ) (d^2/(384*qreal L^2)) by positivity)
  rw [lt_min_iff] at hb
  have h₁ : ε*(384*qreal L^2) < d^2 := (lt_div_iff₀ (by positivity)).mp hb.2
  refine ⟨ε/2,by positivity,fun S hsmall => ?_⟩
  let s := (1-ε)/S.r^2
  let t := (1-ε/2)/S.r^2
  let z := 16*ε^2
  have hr := pow_pos S.hr.1 2
  have hs : 0 < s := div_pos (by linarith [hb.1]) hr
  have hst : s < t := (div_lt_div_iff_of_pos_right hr).mpr (by linarith)
  have hse : s*S.r^2 = 1-ε := div_mul_cancel₀ _ hr.ne'
  have hte : t*S.r^2 = 1-ε/2 := div_mul_cancel₀ _ hr.ne'
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold z
    exact ⟨by positivity,by nlinarith [hb.1]⟩
  obtain ⟨μ,hf,hi,h⟩ := S.remove_reveals hs.le hst.le hz
  have hsig := hx S hsmall ε s z hs.le hz he (by linarith [hb.1]) hse rfl μ hf hi
  have hl := S.signal_energy hq' hi μ.property
  have hm : S.r^2*d^2/6 ≤ S.coupling μ.val μ.val/2 := by
    unfold Hamiltonian at hl
    linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hsig.le 2) hr.le]
  have hlow := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hst.le)).trans h
  have hcost : 2*t*z*S.slopeBound < (t-s)*(S.r^2*d^2/6) := by
    calc
      _ ≤ 2*t*z*(S.r^2*qreal L^2) := mul_le_mul_of_nonneg_left S.scale_slope
        (mul_nonneg (mul_nonneg (by norm_num) (hs.trans hst).le) hz.1)
      _ = 32*(1-ε/2)*ε^2*qreal L^2 := by unfold z; rw [← hte]; ring
      _ ≤ 32*ε^2*qreal L^2 := by linarith only [mul_nonneg (pow_pos he 3).le (sq_nonneg (qreal L))]
      _ < ε*d^2/12 := by linarith only [mul_lt_mul_of_pos_left h₁ he]
      _ = _ := by linarith only [congrArg (fun x => x*d^2) hte,congrArg (fun x => x*d^2) hse]
  have hf' : 0 < S.F t := by linarith only [hlow,hcost]
  exact (mul_le_mul_of_nonneg_right ((S.positive_iff (hs.trans hst)).mp hf').le hr.le).trans_eq hte

end Astra.Sym

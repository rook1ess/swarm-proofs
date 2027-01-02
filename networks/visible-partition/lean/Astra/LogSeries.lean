module

public import Astra.ResidualOrder

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

def logCoef (k : ℕ) : ℝ := 1/((k+1:ℝ)*(k+2:ℝ))

theorem logCoef_range (k : ℕ) : logCoef k ∈ Set.Ioc (0:ℝ) 1 := by
  unfold logCoef
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem log_series {x : ℝ} (h : |x| < 1) :
    HasSum (fun k : ℕ => logCoef k*x^(k+2)) (Λ (1-x)) := by
  have he := Real.hasSum_pow_div_log_of_abs_lt_one h
  have hh := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,pow_one,div_one] at hh
  convert (he.mul_left x).sub hh using 1
  · funext k
    simp only [logCoef,Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+1+1 = k+2 by ring,pow_succ x (k+1)]
    field_simp
    ring
  · unfold Λ; ring

variable {L : Type} [Fintype L] {D : Evaluator L}

theorem LinearEval.zero (hd : LinearEval D) : D (fun _ => 0) = 0 := by
  simpa only [zero_mul] using! hd.scale (continuous_const (y := (1:ℝ))) 0

theorem Limited.continuousMap (hd : Limited D) :
    ∃ G : C(Msg L,ℝ) →L[ℝ] ℝ, ∀ f, G f = D f := by
  let g : C(Msg L,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => D f
    map_add' := fun f h => hd.1.plus f.continuous h.continuous
    map_smul' := fun a f => hd.1.scale f.continuous a }
  obtain ⟨M,hm⟩ := hd.2
  suffices hb : ∀ f, ‖g f‖ ≤ M*‖f‖ from ⟨g.mkContinuous M hb,fun _ => rfl⟩
  intro f
  change ‖D f‖ ≤ _
  rcases (norm_nonneg f).eq_or_lt with h|h
  · have he : f = 0 := norm_eq_zero.mp h.symm
    rw [he]
    change ‖D (fun _ => 0)‖ ≤ _
    simp only [hd.1.zero,norm_zero,mul_zero,le_refl]
  have hh (u) : |‖f‖⁻¹*f u| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one,← Real.norm_eq_abs]
    exact f.norm_coe_le_norm u
  have he := hm (fun u => ‖f‖⁻¹*f u) (continuous_const.mul f.continuous) hh
  rw [hd.1.scale f.continuous _,abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_comm] at he
  rw [Real.norm_eq_abs]
  exact he

theorem Limited.series [Nonempty L] (hd : Limited D) {F : ℕ → Msg L → ℝ} {g : Msg L → ℝ}
    {v : ℕ → ℝ} (hv : Summable v) (hc : ∀ k, Continuous (F k))
    (hb : ∀ k u, |F k u| ≤ v k) (hs : ∀ u, HasSum (fun k => F k u) (g u)) :
    HasSum (fun k => D (F k)) (D g) := by
  let P (k : ℕ) : C(Msg L,ℝ) := ⟨F k,hc k⟩
  have hP : Summable P := by
    apply Summable.of_norm_bounded hv
    intro k
    apply ((P k).norm_le ((abs_nonneg _).trans (hb k (origin L)))).mpr
    intro u; rw [Real.norm_eq_abs]; exact hb k u
  obtain ⟨G,hG⟩ := hd.continuousMap
  have he : (⇑(∑' k, P k)) = g := funext fun u =>
    (ContinuousMap.hasSum_apply hP.hasSum u).unique (hs u)
  have hh := hP.hasSum.mapL G
  simp only [hG,he] at hh
  exact hh

end Astra

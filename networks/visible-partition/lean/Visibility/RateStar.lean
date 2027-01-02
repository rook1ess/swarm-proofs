module
public import Visibility.RateVertex

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The increment over one vertex against the window of the larger graph. -/
namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric MarkFlow
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {d b ρ T ε : ℝ}

abbrev ErrorIndex (T : ℝ) :=
  Set.Icc (0:ℝ) T × Set.Icc (0:ℝ) T × Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1

omit [DecidableEq L] in
theorem vertex_penalty (b d c C : ℝ) {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 < B) (hp : 0 < ρ)
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Ioc 0 T, ∀ D ∈ Set.Icc (0:ℝ) 1, ∀ E : ℝ, 0 ≤ E →
      vertexError M n t b d ρ c C A B D E ≤ ε+K*(D+E) := by
  let f := fun p : ErrorIndex T => A*motionFunction M b d ρ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2+
    adjacentFunction M b d ρ c C p.1 p.2.1 p.2.2.1 p.2.2.2.2
  let g := fun p : ErrorIndex T => (p.2.2.1:ℝ)+p.2.2.2.1+p.2.2.2.2
  have hf : Continuous f := by
    apply (continuous_const.mul ((motion_cont M b d hp).comp (f := fun p : ErrorIndex T =>
      ((p.2.1:ℝ),(p.2.2.1:ℝ),(p.2.2.2.1:ℝ),(p.2.2.2.2:ℝ))) (by fun_prop))).add
    exact (adjacent_cont M b d c C hp).comp (f := fun p : ErrorIndex T =>
      ((p.1:ℝ),(p.2.1:ℝ),(p.2.2.1:ℝ),(p.2.2.2.2:ℝ))) (by fun_prop)
  have hg : Continuous g := by unfold g;fun_prop
  have hn (p : ErrorIndex T) (_ : p ∈ Set.univ) : 0 ≤ g p :=
    add_nonneg (add_nonneg p.2.2.1.2.1 p.2.2.2.1.2.1) p.2.2.2.2.2.1
  have hz (p : ErrorIndex T) (_ : p ∈ Set.univ) (he : g p = 0) : f p ≤ 0 := by
    obtain ⟨t,s,e,u,D⟩ := p
    have h₁ := e.2.1
    have h₂ := u.2.1
    have h₃ := D.2.1
    change (e:ℝ)+u+D = 0 at he
    have e₁ : (e:ℝ) = 0 := by linarith
    have e₂ : (u:ℝ) = 0 := by linarith
    have e₃ : (D:ℝ) = 0 := by linarith
    change A*motionFunction M b d ρ s e u D+adjacentFunction M b d ρ c C t s e D ≤ 0
    rw [e₁,e₂,e₃,adjacent_zero]
    simp [motionFunction]
  obtain ⟨K,hK,h⟩ := compact_penalty isClosed_univ hf hg hn hz (half_pos hε)
  refine ⟨K+B,add_pos hK hB,?_⟩
  have hl : Tendsto (fun n : ℕ => (B*T+3*K)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [hl.eventually_lt_const (half_pos hε),eventually_ge_atTop (1:ℕ)] with n hh hn'
  intro t ht D hD E hE
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hpos : (0:ℝ) < n := by linarith
  have hs := old_pos ht.1 hpos
  have hl' := old_lt ht.1 n
  have hgap : t-oldDensity n t ≤ T/n := by
    rw [old_gap]
    exact (div_le_div_of_nonneg_right ht.2 (by positivity)).trans
      (div_le_div_of_nonneg_left hT hpos (by linarith))
  have hu₁ : 2/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hu₂ : 2/((n:ℝ)+1) ≤ 2/n := div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
  have hq := h (⟨t,ht.1.le,ht.2⟩,⟨oldDensity n t,hs.le,hl'.le.trans ht.2⟩,
    ⟨1/n,by positivity,(div_le_one hpos).mpr hp'⟩,⟨2/((n:ℝ)+1),by positivity,hu₁⟩,⟨D,hD⟩)
    (Set.mem_univ _)
  change A*motionFunction M b d ρ (oldDensity n t) (1/n) (2/((n:ℝ)+1)) D+
    adjacentFunction M b d ρ c C t (oldDensity n t) (1/n) D ≤
      ε/2+K*(1/n+2/((n:ℝ)+1)+D) at hq
  rw [← motion_eq,← adjacent_eq] at hq
  rw [vertexError,abs_of_nonpos (by linarith : oldDensity n t-t ≤ 0)]
  have h₁ : B*(-(oldDensity n t-t)) ≤ B*(T/n) := mul_le_mul_of_nonneg_left (by linarith) hB.le
  have h₂ : K*(1/n+2/((n:ℝ)+1)) ≤ K*(3/n) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply (add_le_add le_rfl hu₂).trans_eq
    ring
  have h₃ : B*(T/n)+K*(3/n) = (B*T+3*K)/n := by ring
  nlinarith only [hq,h₁,h₂,h₃,hh,mul_nonneg hB.le hD.1,mul_nonneg hK.le hE]

end Side

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {d b r : ℝ}
open MeasureTheory Pin SBM Astra.Binary Grow
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) {t : ℝ}
open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)
variable {T U D s z C ε : ℝ}

omit [Nonempty L] [DecidableEq L] in
/-- A weak clock changes the potential by a multiple of its strength. -/
theorem pulse_shift (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Y : Type v} [Fintype Y] (W : Side L Y) (t : ℝ), 0 ≤ t → t ≤ T →
      ∀ (z : ℝ) (hz : 0 ≤ z) (μ : Law L),
        |pulsePotential M W H t hz μ-W.potential M t μ| ≤ B*z := by
  obtain ⟨b,hb,hu⟩ := M.bound
  obtain ⟨A,hA,h⟩ := bound_exists H
  refine ⟨exp (T*b)*A,by positivity,?_⟩
  intro Y _ W t ht hT z hz μ
  rw [← pulse_potential_zero M W H ht,pulsePotential,pulsePotential,add_sub_add_left_eq_sub]
  have he : M.bpValue t μ (pulseCost W H hz)-M.bpValue t μ (pulseCost W H (z := 0) le_rfl) =
      M.bpValue t μ (pulseCost W H hz-pulseCost W H (z := 0) le_rfl) := by
    rw [sub_eq_iff_eq_add,← value_add M ht,sub_add_cancel]
  rw [he]
  apply (M.bpSize ht hu μ _).trans
  rw [mul_assoc]
  have hn : ‖pulseCost W H hz-pulseCost W H (z := 0) le_rfl‖ ≤ A*z := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hA hz)]
    intro u
    have hh := charge_lip (state u) W H h le_rfl hz
    rw [sub_zero] at hh
    exact hh
  have hb' : (0:ℝ) < b := hb
  gcongr

variable {I : Type u} [Fintype I] (R : I → Side L Bool)
    (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

/-- The root entropy at any nearby law is paid by the increment over one vertex. -/
theorem star_window (hb : d ≤ b) (_hb₁ : 1 ≤ b) (hr : 1 < r) (hD : 0 ≤ D) (hT : 0 < T) (hC : 0 < C)
    (hc : WindowControl.{v} M R hd hw C D T U r) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (t : ℝ) (ht : 0 < t), t ≤ T →
      ∀ (sm : Small (t/n) b) {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W D →
      ∀ ν : Law L, M.HasPrior ν → ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
        W.potential M t ν+t*M.H ν ≤ starJump M W (simultaneous R) n t z+ε+
          B*(windowSize M W (simultaneous R) (nextSmall sm ht) (fun a i => (hw a i).2) z s+
            radius (gap (clockLaw M W (simultaneous R) (n+1) t z) ν) hd b r ^ 2+z) := by
  have h₀ : (0:ℝ) < ε/4 := by positivity
  obtain ⟨ρ,hp,hρ⟩ := Side.one_site_floor M
  let c := max (max b d⁻¹) 2
  have hb' : b ≤ c := (le_max_left ..).trans (le_max_left ..)
  have hi : d⁻¹ ≤ c := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨J,_,hh⟩ := (simultaneous R).direct_bound
  have hg := bounded_moments (simultaneous R) hh
  obtain ⟨A,B,ha,hB,h⟩ := pulse_star.{v} M (simultaneous R) hd hb hr h₀ hw hp hρ hb' hi
    (le_max_right ..) hD (exp_pos _).le hg T U
  obtain ⟨K,hK,hk⟩ := Side.vertex_penalty (ρ := ρ) M b d c (D*exp (U*exp (2*J))) ha hB hp hT.le h₀
  obtain ⟨E,hE,he⟩ := Side.root_penalty M T D hd hb hr h₀
  obtain ⟨F,hF,hf⟩ := pulse_shift.{v} M (simultaneous R) T
  let w := weightCost (Option I) L
  have hw₀ : 0 ≤ w := by
    have := Fintype.card_pos (α := L)
    unfold w weightCost
    unfold rankCost
    positivity
  let G := K*(1+w+C)+E+F+1
  have hG : 0 < G := by unfold G;positivity
  refine ⟨G,hG,?_⟩
  filter_upwards [hk,(tendsto_add_atTop_nat 1).eventually hc] with n hn hl
  intro _ t ht hT' sm Y _ W hW ν hν z s hs hz hU
  have hzp := (hs.trans_le hz).le
  let sm' := nextSmall sm ht
  let hu := fun a i => (hw a i).2
  let x := clockLaw M W (simultaneous R) (n+1) t z
  let X := windowSize M W (simultaneous R) sm' hu z s
  have hx : 0 ≤ X := by
    have hL := loss_nonneg M W (simultaneous R) sm' hu ht hzp hd hb hr.le
    have hL' := hL.trans (hl t ht hT' sm' W hW z s hs hz hU)
    exact (mul_nonneg_iff_of_pos_left hC).mp hL'
  let P := clockBurden M W (simultaneous R) sm' hu z
  let Q := clockDispersion M W (simultaneous R) sm' hu z hd r
  have hP₀ : 0 ≤ P := burden_nonneg M W _ _ _ hzp
  have hP₁ : P ≤ 1 := by
    apply observed_le _ _ _ (Nat.cast_nonneg _) hzp
      (limited_dependence (labelsAt (n+1)) (uniform (Fin (n+1))))
    intro V
    apply (one_reveal (uniform (Fin (n+1))) (labelsAt (n+1)) V).trans
    have h₁ := precision_nonneg (uniform (Fin (n+1))) (labelsAt (L := L) (n+1)) V
    have h₂ : next (uniform (Fin (n+1))) (labelsAt (L := L) (n+1))
        (precision (uniform (Fin (n+1))) (labelsAt (n+1))) V ≤ 1 := by
      apply le_trans (expect_mono _ fun i => expect_mono _ fun a => precision_le _ _ _)
      simp only [expect_const,le_refl]
    linarith
  have hP₂ : P ≤ w*X^2 := clock_burden M W R sm' hu hs hz
  have hP₃ : P ≤ (1+w)*X := by
    rcases le_total X 1 with h₁|h₁
    · nlinarith [mul_nonneg hw₀ (mul_nonneg hx (sub_nonneg.mpr h₁))]
    · nlinarith [mul_nonneg hw₀ hx]
  have hQ₀ : 0 ≤ Q := clock_dispersion_nonneg _ _ _ _ _ hzp hd hb hr.le
  have hQ : Q ≤ C*X := (dispersion_le_loss M W _ sm' hu ht z hd r).trans
    (hl t ht hT' sm' W hW z s hs hz hU)
  have h₁ := h n t ht hT' sm W hW z hzp hU
  have h₂ := hn t ⟨ht,hT'⟩ P ⟨hP₀,hP₁⟩ Q hQ₀
  have h₃ := (abs_le.mp (hf W t ht.le hT' z hzp x)).1
  have h₄ := (abs_le.mp (he ⟨t,ht.le,hT'⟩ ⟨t,ht.le,hT'⟩ (W.signalPoint hW) x ν)).1
  have ht' : t ∈ Set.Icc (0:ℝ) T := ⟨ht.le,hT'⟩
  have e₁ (μ : Law L) (hm : M.HasPrior μ) : W.potential M t μ+t*M.H μ =
      Side.rootFamily M T D ((⟨t,ht'⟩,W.signalPoint hW),μ)+W.offset M := by
    rw [← W.root_value M ht' hW,Side.potential,W.adjusted_exact M ht.le hm]
    ring
  rw [e₁ ν hν]
  have e₂ := e₁ x (clock_prior M W _ _ _ _)
  have h₅ : K*(P+Q) ≤ K*(1+w+C)*X := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have hr₀ := sq_nonneg (radius (gap x ν) hd b r)
  dsimp only at h₁ h₄
  rw [sub_self,abs_zero,zero_add] at h₄
  change _ ≤ _+ε+G*(X+radius (gap x ν) hd b r ^ 2+z)
  have h₆ : K*(1+w+C)*X ≤ G*X := mul_le_mul_of_nonneg_right (by unfold G;linarith) hx
  have hm₀ : 0 ≤ K*(1+w+C) := by positivity
  have h₇ : E*radius (gap x ν) hd b r ^ 2 ≤ G*radius (gap x ν) hd b r ^ 2 :=
    mul_le_mul_of_nonneg_right (by unfold G;linarith) hr₀
  have h₈ : F*z ≤ G*z := mul_le_mul_of_nonneg_right (by unfold G;linarith) hzp
  change pulsePotential M W (simultaneous R) t hzp x+t*M.H x ≤ _+ε/4+
    Side.vertexError M n t b d ρ c _ A B P Q at h₁
  linarith only [h₁,h₂,h₃,h₄,e₂,h₅,h₆,h₇,h₈,hε]

end ReplicaMetric
end Visibility

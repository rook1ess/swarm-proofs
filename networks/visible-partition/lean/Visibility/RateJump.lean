module
public import Visibility.RateFamily

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Increments over one vertex: an upper bound in terms of the window and a crude lower bound. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L}
  {d b r t T D C U₀ ε : ℝ} {n : ℕ} [NeZero n]

theorem jump_window {I : Type u} [Fintype I] {R : I → Side L Bool} {hd : 0 < d}
    {hw : ∀ a i, M.kernel a i ∈ Set.Icc d b} (hb : d ≤ b) (hr : 1 < r) (hD : 0 ≤ D) (hT : 0 < T)
    (hC : 0 < C) (hc : WindowControl.{0} M R hd hw C D T U₀ r) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (t : ℝ) (ht : 0 < t), t ≤ T →
      ∀ (sm : Small (t/n) b) {Y : Type} [Fintype Y] (W : Side L Y), MomentBound W D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U₀ →
        priceJump M W (simultaneous R) n t z ≤
          W.potential M t (clockLaw M W (simultaneous R) (n+1) t z)+ε+
          B*(windowSize M W (simultaneous R) (nextSmall sm ht) (fun a i => (hw a i).2) z s+z) := by
  have h₀ : (0:ℝ) < ε/4 := by positivity
  obtain ⟨ρ,hp,hρ⟩ := Side.one_site_floor M
  let c := max (max b d⁻¹) 2
  have hb' : b ≤ c := (le_max_left ..).trans (le_max_left ..)
  have hi : d⁻¹ ≤ c := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨J,_,hh⟩ := (simultaneous R).direct_bound
  have hg := bounded_moments (simultaneous R) hh
  obtain ⟨A,B,ha,hB,h⟩ := pulse_increment.{0} M (simultaneous R) hd hb hr h₀ hw hp hρ hb' hi
    (le_max_right ..) hD (exp_pos _).le hg T U₀
  obtain ⟨K,hK,hk⟩ := Side.vertex_penalty (ρ := ρ) M b d c (D*exp (U₀*exp (2*J))) ha hB hp hT.le h₀
  obtain ⟨F,hF,hf⟩ := pulse_shift.{0} M (simultaneous R) T
  let w := weightCost (Option I) L
  have hw₀ : 0 ≤ w := by
    have := Fintype.card_pos (α := L)
    unfold w weightCost
    unfold rankCost
    positivity
  let G := K*(1+w+C)+F+1
  have hG : 0 < G := by unfold G;positivity
  refine ⟨G,hG,?_⟩
  filter_upwards [hk,(tendsto_add_atTop_nat 1).eventually hc] with n hn hl
  intro _ t ht hT' sm Y _ W hW z s hs hz hU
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
  have hP₀ : 0 ≤ P := ReplicaMetric.burden_nonneg M W _ _ _ hzp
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
  have h₃ := (abs_le.mp (hf W t ht.le hT' z hzp x)).2
  have h₅ : K*(P+Q) ≤ K*(1+w+C)*X := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have hm₀ : 0 ≤ K*(1+w+C) := by positivity
  have h₆ : K*(1+w+C)*X ≤ G*X := mul_le_mul_of_nonneg_right (by unfold G;linarith) hx
  have h₈ : F*z ≤ G*z := mul_le_mul_of_nonneg_right (by unfold G;linarith) hzp
  change priceJump M W (simultaneous R) n t z ≤ pulsePotential M W (simultaneous R) t hzp x+ε/4+
    Side.vertexError M n t b d ρ c _ A B P Q at h₁
  change _ ≤ W.potential M t x+ε+G*(X+z)
  linarith only [h₁,h₂,h₃,h₅,h₆,h₈,hε]

omit [DecidableEq L] [Nonempty L] in
theorem psi_cap (M : SBM L) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0:ℝ) T, ∀ μ : Law L, M.psi t μ ≤ B := by
  have hc : Continuous fun x : AllLaws L T => M.potential x.1.val x.2+x.1.val*M.H x.2 :=
    (M.all_value_cont T).add ((continuous_subtype_val.comp continuous_fst).mul
      (M.H_cont.comp continuous_snd))
  obtain ⟨B,hB⟩ := (isCompact_univ (X := AllLaws L T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun t ht μ => ?_⟩
  have h := hB (⟨t,ht⟩,μ) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h
  have e : M.potential t μ+t*M.H μ = M.psi t μ := by unfold SBM.potential;ring
  change |M.potential t μ+t*M.H μ| ≤ B at h
  rw [e] at h
  exact ((le_abs_self _).trans h).trans (le_max_left _ _)

omit [DecidableEq L] [Nonempty L] in
theorem cost_append {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (V : Side L Z)
    (u : Msg L) : W.cost u ≤ (W.append V).cost u := by
  rw [← W.coord_info u,← (W.append V).coord_info u,Side.append_info]
  exact le_add_of_nonneg_right (expect_nonneg _ fun _ => V.info_pos _)

omit [Nonempty L] in
/-- One more vertex never loses more than a constant compared with the root functional. -/
theorem star_floor {Z : Type*} [Fintype Z] (H : Side L Z) (_hd : 0 < d)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ), 0 < t → t ≤ T → ∀ _ : Small (t/n) b,
      ∀ {Y : Type} [Fintype Y] (W : Side L Y) (z : ℝ), 0 ≤ z → ∀ ν : Law L, M.HasPrior ν →
        W.potential M t ν+t*M.H ν ≤ starJump M W H n t z+C := by
  obtain ⟨B,hB,hpsi⟩ := psi_cap M T
  let q := (Fintype.card L:ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨B+(exp (T*b)+1)*q,by positivity,?_⟩
  intro n _ t ht hT sm Y _ W z hz ν hν
  have hu (a i) := (hw a i).2
  let s := oldDensity n t
  have hn := count_pos n
  have hs : 0 < s := old_pos ht hn
  have sm' : Small (t/((n+1:ℕ):ℝ)) b := nextSmall sm ht
  have hroot (Q : FiniteLaw (Labels n L)) : |M.rootTest s W.signal Q| ≤ q := by
    apply abs_expect_le
    intro y
    exact (W.signal.norm_coe_le_norm _).trans W.signal_cap
  have hstar {Z' : Type _} [Fintype Z'] (V : Side L Z') (Q : FiniteLaw (Labels n L)) :
      W.offset M-q ≤ (W.append V).chargeStar M s Q := by
    have h₁ : 0 ≤ M.birthKL s Q := by
      apply kl_nonneg
      · exact M.birth_pos (old_small sm ht) hu Q
      · exact null_pos (old_small sm ht).domain
    have h₂ : M.rootTest s (costTest W) Q ≤ M.rootTest s (costTest (W.append V)) Q :=
      expect_mono _ fun y => cost_append W V _
    have h₃ := W.root_signal M s Q
    have h₄ := (abs_le.mp (hroot Q)).2
    unfold Side.chargeStar
    linarith
  have hpot : W.potential M t ν+t*M.H ν ≤ B+W.offset M+exp (T*b)*q := by
    have h₁ : W.potential M t ν+t*M.H ν = W.adjustedSite M t ν := by
      rw [Side.potential,W.adjusted_exact M ht.le hν]
      ring
    have h₂ := M.bpSize ht.le hu ν W.signal
    have h₃ : exp (t*b)*‖W.signal‖ ≤ exp (T*b)*q := by
      have hb₀ := sm.hpos.le
      have h₄ := W.signal_cap
      gcongr
    have h₄ := (abs_le.mp (h₂.trans h₃)).1
    have h₅ := hpsi t ⟨ht.le,hT⟩ ν
    rw [h₁,Side.adjustedSite]
    linarith
  have hlim := star_jump_limit M W H sm hu ht hz
  have hlow : W.offset M-q ≤ starJump M W H n t z := by
    apply ge_of_tendsto' hlim
    intro p
    have h₁ := (augmented W H (n+1) z p).marked_increment M sm' hu
    dsimp only at h₁
    rw [h₁,add_sub_cancel_left]
    have h₂ := (augmented W H (n+1) z p).full_mono M (n := n) s
      (F := fun _ => W.offset M-q) (G := (augmented W H (n+1) z p).chargeStar M s)
      (fun Q => hstar (packet H (n+1) z p) Q)
    rwa [Side.full_const] at h₂
  have e : (exp (T*b)+1)*q = exp (T*b)*q+q := by ring
  rw [e]
  linarith

end Rate
end Visibility

module
public import Visibility.GroupsStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! One slot is exchanged for density: the differential inequality is integrated
over one step. The hidden part is bounded for one network that serves the step. -/

set_option linter.unusedSectionVars false

/-- An exponentially small quantity times the size is bounded. -/
theorem exp_over {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) : Real.exp (-(c*n)) ≤ 1/c/n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ := Real.add_one_le_exp (c*n)
  have h₂ := Real.exp_pos (c*n)
  rw [Real.exp_neg,div_div,one_div,inv_le_inv₀ h₂ (by positivity)]
  linarith

namespace Route
open MarkFlow Marks Twin Split Tails ReplicaMetric Pin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {S : Sizes} {μ : ℝ} {hμ : 0 < μ}

theorem total_spent (A : Messages L) (m n : ℕ) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q t (M.iid n) (M.iid n) =
      spent M π (before M π S hμ A m hq) S.z t n :=
  (before_twin M π S hμ A m hq _ _ _).symm

/-- One step of the path. -/
theorem one_step {A : Messages L} {m : ℕ} {l κ b x y X A₁ B ε δ c₀ : ℝ} (hl : 0 < l)
    (hκ : 0 < κ) (hκl : (1+κ)*l < 1) (hb : 1 ≤ b) (hx : 0 ≤ x) (hxy : x+l*μ < y) (hy : y ≤ X)
    (hm : ∀ a c, M.kernel a c ≤ b) (hw : ∀ a c, (M.quotient π).kernel a c ≤ b)
    (hR₁ : ∀ {n : ℕ} (i : Fin n) (P Q : FiniteLaw (Labels n L)),
      c₀*twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
        (fun P Q => gapSq (coarse π P i) (coarse π Q i)) P Q ≤
        twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
          (refAt π (rateRef M π A) i) P Q)
    (hR₂ : ∀ {q : ℝ}, q ∈ Set.Icc (0:ℝ) 1 → ∀ {n : ℕ} (i : Fin n) (P Q : FiniteLaw (Labels n L)),
      twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
        (fun P Q => (1-q)*refAt π (rateRef M π A) i P Q+
          q*twin ((slot M hμ A).atLabel i).kernel ((slot M hμ A).atLabel i).kernel
            (refAt π (rateRef M π A) i) P Q) P Q ≤
        (1+κ/4)*(1/μ)*twin ((bundle M π S hμ A m).column n).kernel
          ((bundle M π S hμ A m).column n).kernel (markCost (slot M hμ A) i) P Q)
    (hD : ∀ {n : ℕ} [NeZero n] {x q : ℝ → ℝ} {x' q' τ : ℝ}, HasDerivAt x x' τ →
      HasDerivAt q q' τ → 0 ≤ x' → q'*(1:ℕ) = -((1+κ)*(1/μ)*x') → q τ ∈ Set.Ioo (0:ℝ) 1 →
      q' ≤ 0 → Small (x τ/n) b → x τ ≤ X →
      (∀ (i : Fin n) P Q, c₀*twin ((bundle M π S hμ A m).column n).kernel
        ((bundle M π S hμ A m).column n).kernel (fun P Q =>
          gapSq (coarse π P i) (coarse π Q i)) P Q ≤
        twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
          (refAt π (rateRef M π A) i) P Q) →
      (∀ (i : Fin n) P Q, twin ((bundle M π S hμ A m).column n).kernel
        ((bundle M π S hμ A m).column n).kernel (fun P Q =>
          (1-q τ)*refAt π (rateRef M π A) i P Q+
            q τ*twin ((slot M hμ A).atLabel (n := n) i).kernel ((slot M hμ A).atLabel i).kernel
              (refAt π (rateRef M π A) i) P Q) P Q ≤
        (1+κ/4)*(1/μ)*twin ((bundle M π S hμ A m).column n).kernel
          ((bundle M π S hμ A m).column n).kernel (markCost (slot M hμ A) i) P Q) →
      ∀ P : FiniteLaw (Labels n L),
        staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) (q τ) (x τ)
          (window π S.z fun P _ => hiddenPart M π P) P P ≤ A₁ →
        n*staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) (q τ) (x τ)
          (atypical M π (rateRef M π A) ε δ S.z) P P ≤
          A₁*(1+total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z (q τ) (x τ) P P) →
        ∃ D, HasDerivAt (fun s => total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z
          (q s) (x s) P P) D τ ∧
          D ≤ x'*B*(1+total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z
            (q τ) (x τ) P P))
    (h₁ : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (_ : q ∈ Set.Ioo (0:ℝ) 1), ∀ t, 0 < t → t ≤ y →
      staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t
        (window π S.z fun P _ => hiddenPart M π P) (M.iid n) (M.iid n) ≤ A₁)
    (h₂ : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (_ : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → x ≤ t → t ≤ y →
        n*staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t
          (atypical M π (rateRef M π A) ε δ S.z) (M.iid n) (M.iid n) ≤
            A₁*(1+total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q t
              (M.iid n) (M.iid n)))
    (hk : Kept M π (bundle M π S hμ A (m+1)) S.z x) :
    Kept M π (bundle M π S hμ A m) S.z (x+l*μ) := by
  obtain ⟨B₀,hk⟩ := hk
  have hκl₀ : 0 < (1+κ)*l := by positivity
  let η := (1-(1+κ)*l)/2
  have hη : 0 < η := by
    have : 0 < 1-(1+κ)*l := by linarith
    positivity
  have hη₂ : 1-2*η = (1+κ)*l := by simp only [η]; ring
  have hy₀ : 0 < y := by have : 0 < l*μ := by positivity
                         linarith
  have hlim : ∀ᶠ n : ℕ in atTop, x+1/(n:ℝ)+l*μ ≤ y := by
    have h : Tendsto (fun n : ℕ => x+1/(n:ℝ)+l*μ) atTop (𝓝 (x+0+l*μ)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.const_add x).add_const _
    rw [add_zero] at h
    exact h.eventually_le_const hxy
  refine ⟨Real.exp (l*μ*B)*(1+B₀),?_⟩
  filter_upwards [hk,h₁,h₂,hlim,SBM.small_eventually hy₀ hb] with n hk h₁ h₂ hlim sm _
  have hn : (0:ℝ) < n := sm.1
  have hn₁ : 0 < 1/(n:ℝ) := by positivity
  have hlμ : 0 < l*μ := by positivity
  let ξ : ℝ → ℝ := fun τ => x+1/(n:ℝ)+l*μ*τ
  let q : ℝ → ℝ := fun τ => (1-η)-(1-2*η)*τ
  have hq (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) : q τ ∈ Set.Ioo (0:ℝ) 1 := by
    have e : q τ = 1-η-(1+κ)*l*τ := by simp only [q,hη₂]
    have t₁ : 0 ≤ (1+κ)*l*τ := mul_nonneg hκl₀.le hτ.1
    have t₂ : (1+κ)*l*τ ≤ (1+κ)*l*1 := mul_le_mul_of_nonneg_left hτ.2 hκl₀.le
    rw [e]
    constructor <;> linarith
  have hξ (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) : 0 < ξ τ ∧ x ≤ ξ τ ∧ ξ τ ≤ y := by
    have t₁ : 0 ≤ l*μ*τ := mul_nonneg hlμ.le hτ.1
    have t₂ : l*μ*τ ≤ l*μ*1 := mul_le_mul_of_nonneg_left hτ.2 hlμ.le
    simp only [ξ]
    refine ⟨?_,?_,?_⟩ <;> linarith
  have small (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Small (ξ τ/n) b :=
    sm.2.reduce (div_pos (hξ τ hτ).1 hn) (div_le_div_of_nonneg_right (hξ τ hτ).2.2 hn.le)
  let f : ℝ → ℝ := fun τ => total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z
    (q τ) (ξ τ) (M.iid n) (M.iid n)
  have hf : ∀ τ ∈ Set.Icc (0:ℝ) 1, ∃ D, HasDerivAt f D τ ∧ D ≤ l*μ*B*(1+f τ) := by
    intro τ hτ
    have d₁ : HasDerivAt ξ (l*μ) τ :=
      (((hasDerivAt_id' τ).const_mul (l*μ)).const_add (x+1/(n:ℝ))).congr_deriv (mul_one _)
    have d₂ : HasDerivAt q (-(1-2*η)) τ :=
      (((hasDerivAt_id' τ).const_mul (1-2*η)).const_sub (1-η)).congr_deriv (by ring)
    refine hD d₁ d₂ hlμ.le ?_ (hq τ hτ) (by rw [hη₂]; linarith) (small τ hτ)
      ((hξ τ hτ).2.2.trans hy) (fun i P Q => hR₁ i P Q)
      (fun i P Q => hR₂ ⟨(hq τ hτ).1.le,(hq τ hτ).2.le⟩ i P Q) (M.iid n)
      (h₁ _ (hq τ hτ) _ (hξ τ hτ).1 (hξ τ hτ).2.2)
      (h₂ _ (hq τ hτ) _ (hξ τ hτ).1 (hξ τ hτ).2.1 (hξ τ hτ).2.2)
    rw [hη₂]
    have := hμ.ne'
    push_cast
    field_simp
  have hgrow := Twin.growth hf
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have e₀ : ξ 0 = x+1/n := by simp [ξ]
  have e₁ : ξ 1 = x+l*μ+1/n := by simp only [ξ]; ring
  have start : f 0 ≤ B₀ := by
    refine le_trans (le_of_eq (total_spent A m n (hq 0 h0) (ξ 0))) (le_trans ?_ hk)
    have h' : spent M π (before M π S hμ A m (hq 0 h0)) S.z (ξ 0) n ≤
        spent M π (bundle M π S hμ A (m+1)) S.z (ξ 0) n :=
      spent_mono (M := M) (π := π) S.hz (before_bundle (M := M) (π := π) (S := S) (A := A) (m := m)
        hμ (hq 0 h0) (coarser_refl A) (le_refl (m+1))) (hξ 0 h0).1 le_rfl (small 0 h0) hm hw
    refine h'.trans (le_of_eq ?_)
    rw [e₀]
  have finish : spent M π (bundle M π S hμ A m) S.z (x+l*μ+1/n) n ≤ f 1 := by
    refine le_trans ?_ (le_of_eq (total_spent A m n (hq 1 h1) (ξ 1)).symm)
    rw [← e₁]
    exact spent_mono (M := M) (π := π) S.hz (Through.snd (K := (switched (slot M hμ A) (hq 1 h1)).kernel)
      (K' := (switched (slot M hμ A) (hq 1 h1)).kernel) (R := (bundle M π S hμ A m).kernel)
        (R' := (bundle M π S hμ A m).kernel)).left (hξ 1 h1).1 le_rfl (small 1 h1) hm hw
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) start)
    (Real.exp_pos (l*μ*B)).le
  linarith

section hidden
variable [DecidableEq L] {T θ s ε δ : ℝ} {a : M.Domain} {Φ : Finset C(Msg L,ℝ)} {A : Messages L}

/-- All thin layers of the tested network. -/
def layers (π : Grouping L C) {z u w : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) [Nonempty L] :=
  ((((((gate (Side.classNoise π) hz).append (gate (Side.classNoise π) hz)).append
    (gate (Side.classNoise π) hu)).append (gate (Side.classNoise π) hu)).append
      (gate (Side.classNoise π) hu)).append (gate (noisy : Side L L) hw))

/-- The hidden part of the network that serves one step is bounded. -/
theorem hidden_network [Nonempty L] (hr : Ready M T θ s a Φ ε δ) {R : ℕ}
    {f : Fin R → C(Msg L,ℝ)} {ε' : ℝ} (hf : ∀ r, Supported (f r)) (hε : ε ≤ ε')
    (hh : ∀ (u w : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1) (K D : ℝ),
      ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) s,
        ∀ {Y : Type u} [Fintype Y] (W : Side L Y), W.Coarse π → W.Ratio D →
          (Side.classNoise π).average a.val-ε' ≤
            W.fullEval M (n := n) t (fun P => (Side.classNoise π).average (SBM.emp P)) →
          (∀ r, (SBM.tested π W hu hw).fullEval M (n := n) t (hit fun P =>
            Visibility.Star.eval (f r) a.val+ε' ≤ Visibility.Star.eval (f r) (SBM.emp P)) ≤ K/n) →
          M.hiddenPower π W t n ≤ B)
    (hΦ : ∀ r, f r ∈ Φ) (hΦ' : costTest (Side.classNoise π) ∈ Φ) (he : M.Equitable π)
    (hA' : Even M π A) {k : ℕ}
    (hA : Under A.ν A.w a.val) (hg : M.pair M.top a-δ ≤ gain M A.ν A.w) (hS : S.θ = θ)
    (hN : 1/δ ≤ S.N) (hδ : μ ≤ δ) {y : ℝ} (hy : 0 < y) (hys : y ≤ s) (h₁ : y+θ+k*μ ≤ T)
    (h₂ : T ≤ y+θ+(k+3)*μ) {u w : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hE : Thin (gate (Side.classNoise π) S.hz) δ) (hE' : Thin (layers π S.hz hu hw) δ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      M.hiddenPower π (upper M π S hμ A k) y n ≤ B := by
  obtain ⟨η',hδη,hc,_,h⟩ := hr
  obtain ⟨k₁,k₂,_⟩ := h A hA hg S hS hN μ hμ hδ y hy.le k h₁ h₂
  let W₀ := bare M S hμ A k
  let Z := gate (Side.classNoise π) S.hz
  let U := gate (Side.classNoise π) hu
  let V := gate (noisy : Side L L) hw
  let W := upper M π S hμ A k
  have hco : W.Coarse π := coarse_append (coarse_bare he hA' S hμ k)
    (coarse_append (coarse_gate coarse_noise S.hz) (coarse_gate coarse_noise S.hz))
  obtain ⟨D,_,hD⟩ := ratio_exists W
  have hlow := Close.gain_lower hc hy hys k₁ k₂ (hE.mono hδη) (H := Side.classNoise π) S.hz hΦ'
  have iso₁ : ((W₀.append Z).append Z).Iso W := Side.Iso.assoc _ _ _
  have e₁ : ((W₀.append (Z.append Z)).append U).Iso (W₀.append ((Z.append Z).append U)) :=
    Side.Iso.assoc _ _ _
  have e₂ := (e₁.prod (Side.Iso.refl U)).trans (Side.Iso.assoc W₀ ((Z.append Z).append U) U)
  have e₃ := (e₂.prod (Side.Iso.refl U)).trans
    (Side.Iso.assoc W₀ (((Z.append Z).append U).append U) U)
  have e₄ := (e₃.prod (Side.Iso.refl V)).trans
    (Side.Iso.assoc W₀ ((((Z.append Z).append U).append U).append U) V)
  choose c hc₀ htail using fun r => Close.tail hc hy hys k₁ k₂ (hE'.mono hδη) (hΦ r) (hf r)
  obtain ⟨B,hB⟩ := hh u w hu hw (∑ r, 1/c r) D
  refine ⟨B,?_⟩
  filter_upwards [hB,hlow,eventually_all.mpr htail,(eventually_gt_atTop 0 : ∀ᶠ n : ℕ in atTop, 0 < n)]
    with n hB hlow htail hn _
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine hB y ⟨hy,hys⟩ W hco hD ?_ fun r => ?_
  · have := hlow.2
    have e : ((W₀.append Z).append Z).fullEval M (n := n) y
        (fun P => (Side.classNoise π).average (SBM.emp P)) = W.fullEval M y
          (fun P => (Side.classNoise π).average (SBM.emp P)) := (iso₁.column n).condition_eq _ _
    rw [← e]
    linarith
  · have h₃ := htail r
    have e : (SBM.tested π W hu hw).fullEval M (n := n) y (hit fun P =>
        Visibility.Star.eval (f r) a.val+ε ≤ Visibility.Star.eval (f r) (SBM.emp P)) =
        (W₀.append (layers π S.hz hu hw)).fullEval M (n := n) y (hit fun P =>
          Visibility.Star.eval (f r) a.val+ε ≤ Visibility.Star.eval (f r) (SBM.emp P)) :=
      (e₄.column n).condition_eq _ _
    rw [← e] at h₃
    have h₄ : 1/c r ≤ ∑ r, 1/c r := Finset.single_le_sum (f := fun r => 1/c r)
      (fun r _ => (one_div_pos.mpr (hc₀ r)).le) (Finset.mem_univ r)
    refine le_trans ?_ (h₃.trans ((exp_over (hc₀ r) hn).trans
      (div_le_div_of_nonneg_right h₄ hn'.le)))
    refine condition_mono _ (fun P => condition_mono _ (fun Q => ?_) P) _
    by_cases hQ : Visibility.Star.eval (f r) a.val+ε' ≤ Visibility.Star.eval (f r) (SBM.emp Q)
    · exact (hit_mem _ _).2.trans_eq
        (ite_eq_left ((add_le_add le_rfl hε).trans hQ)).symm
    · exact (le_of_eq (ite_eq_right hQ)).trans (hit_mem _ _).1

end hidden

end Route
end Visibility

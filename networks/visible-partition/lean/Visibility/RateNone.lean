module
public import Visibility.RateSmall

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
There is no sequence of contacts with a growing penalty, near-maximality in both
sizes, and one network much larger than the other.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r : ℝ}

theorem reindex {α : Type*} {U : Ultrafilter ℕ} {f : ℕ → α} {l : Filter α} {φ : ℕ → ℕ}
    (hφ : ∀ᶠ i in (U : Filter ℕ), φ i = i) (h : Tendsto f U l) :
    Tendsto (fun i => f (φ i)) U l := h.congr' (hφ.mono fun i hi => by
  change f i = f (φ i)
  rw [hi])

namespace Contact
variable {D T h₁ H₁ C₃ c₁ K C₀ : ℝ} {I : Type u} [Fintype I] {R : I → Side L Bool}
  {c : ℕ → Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁} {hd : 0 < d}
  {hw : ∀ a i, M.kernel a i ∈ Set.Icc d b}

/-- The errors vanish along contacts with a growing penalty. -/
theorem err_zero (hb : d ≤ b) (hr : 1 ≤ r) (e : ∀ i, Estimates (c i) hd hw r K)
    (hA : Tendsto (fun i => (c i).A) atTop atTop) :
    Tendsto (fun i => (c i).err hd hw r) atTop (𝓝 0) := by
  have hK₀ : 0 < K := (e 0).pos.trans_le (e 0).top
  have hb₀ := hd.trans_le hb
  let P := K*(K+2*b)
  have hP : 0 ≤ P := by unfold P;positivity
  have hy (i) : K*((c i).err hd hw r+(c i).gapSize hd hw r) ≤ P :=
    mul_le_mul_of_nonneg_left (add_le_add (e i).top (gap_cap hd hb hr _ _)) hK₀.le
  exact error_zero hA (fun i => (c i).scale) (fun i => (c i).strength)
    (y := fun i => K*((c i).err hd hw r+(c i).gapSize hd hw r))
    (fun i => mul_nonneg hK₀.le (add_nonneg (e i).pos.le ((c i).gap_nonneg' hd hw hb hr)))
    (fun i => (e i).pos.le) (B := K+P) (c := 1) (C := K) one_pos hK₀ (by positivity)
    (fun i => (e i).top.trans (le_add_of_nonneg_right hP))
    (fun i => (hy i).trans (le_add_of_nonneg_left hK₀.le))
    (fun i => ((e i).lift.trans (hy i)).trans (le_add_of_nonneg_left hK₀.le))
    (fun i => by rw [one_mul];exact (e i).amp) (fun i γ h h' => (e i).curve γ h h')

/-- If the two laws are as close as the errors, the scales contradict each other. -/
theorem close_false {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (hb : d ≤ b) (hr : 1 ≤ r)
    (e : ∀ i, Estimates (c i) hd hw r K) (hA : Tendsto (fun i => (c i).A) atTop atTop)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ i in (U : Filter ℕ), (c i).gapSize hd hw r ≤ B*(c i).err hd hw r) : False := by
  have hK₀ : 0 < K := (e 0).pos.trans_le (e 0).top
  have hX := (err_zero hb hr e hA).mono_left hU
  have hy : ∀ᶠ i in (U : Filter ℕ), K*((c i).err hd hw r+(c i).gapSize hd hw r) ≤
      (K*(1+B))*(c i).err hd hw r := by
    filter_upwards [h] with i hi
    have := mul_le_mul_of_nonneg_left hi hK₀.le
    linarith
  exact scale_false (hA.mono_left hU) (fun i => (c i).scale) (fun i => (c i).strength)
    (y := fun i => K*((c i).err hd hw r+(c i).gapSize hd hw r))
    (fun i => mul_nonneg hK₀.le (add_nonneg (e i).pos.le ((c i).gap_nonneg' hd hw hb hr)))
    (fun i => (e i).pos) hX (B := K*(1+B)) (c := 1) (C := K) one_pos hK₀ (by positivity) hy
    (hy.mono fun i hi => (e i).lift.trans hi)
    (fun i => by rw [one_mul];exact (e i).amp) (fun i γ h h' => (e i).curve γ h h')

theorem no_contacts (hb : d < b) (hd₁ : d ≤ 1/2) (hb₁ : 2 ≤ b) (hr : 1 < r)
    (hw' : ∀ a i, M.kernel a i ∈ Set.Ioo d b) (hs : pathRate d b r < 1)
    (hR : ∀ i, Tuned d b (R i)) (hD : 0 < D) (hT : 0 < T) (hC₀ : 0 < C₀)
    (hc : WindowControl.{0} M R hd hw C₀ D T 1 r) (hh₁ : h₁ ≤ 1/8) (hκ : moment 1*h₁ ≤ 1/2)
    (e : ∀ i, Estimates (c i) hd hw r K) (hA : Tendsto (fun i => (c i).A) atTop atTop)
    {ω : ℕ → ℝ} (hω : ∀ i, 0 ≤ ω i) (hω₀ : Tendsto ω atTop (𝓝 0)) (j : ∀ i, Jumps (c i) (ω i))
    (far : (∀ i, 1/(((c i).m+1:ℕ):ℝ) ≤ (c i).q^(32*(i+1))) ∨
      ∀ i, 1/(((c i).n+1:ℕ):ℝ) ≤ (c i).q^(32*(i+1))) : False := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hK₀ : 0 < K := (e 0).pos.trans_le (e 0).top
  have hX := (err_zero hb.le hr.le e hA).mono_left hU
  have hAU := hA.mono_left hU
  let X := fun i => (c i).err hd hw r
  let ρ := fun i => (c i).gapSize hd hw r
  have hXp (i) : 0 < X i := (e i).pos
  have hρ (i) : 0 ≤ ρ i := (c i).gap_nonneg' hd hw hb.le hr.le
  obtain ⟨t,ht⟩ := real_limit U (f := fun i => (c i).t) (C := T) fun i => by
    rw [abs_of_pos (c i).time]
    exact (c i).top
  have ht₀ : 0 ≤ t := ge_of_tendsto' ht fun i => (c i).time.le
  rcases ht₀.eq_or_lt with ht0|ht0
  · have hl : Tendsto (fun i => exp ((c i).t*2*b)) U (𝓝 1) := by
      have h := ((ht.mul_const 2).mul_const b).rexp
      rwa [← ht0,zero_mul,zero_mul,exp_zero] at h
    refine close_false hU hb.le hr.le e hA (B := 4*K) (by positivity) ?_
    filter_upwards [hl.eventually_le_const (by norm_num : (1:ℝ) < 3/2)] with i hi
    have h := small_gap (c i).W hd hb hr hw (c i).time.le hi (c i).mu.val ((c i).nu hw).val
    have h₁ := (e i).left
    have h₂ := (e i).right
    change radius (gap ((c i).nu hw).val (c i).mu.val) hd b r ≤ _
    change radius (errorMap M (c i).W (c i).time.le ((c i).nu hw).val) hd b r ≤ _ at h₂
    linarith
  obtain ⟨μ₀,hμ⟩ := domain_limit (U := U) fun i => (c i).mu
  obtain ⟨ν₀,hν⟩ := domain_limit (U := U) fun i => (c i).nu hw
  have hsq : Tendsto (fun i => K*X i^2) U (𝓝 0) := by
    have h := (hX.pow 2).const_mul K
    rwa [zero_pow (by norm_num),mul_zero] at h
  have hread {x : ℕ → M.Domain} {x₀ : M.Domain} (hx : Tendsto x U (𝓝 x₀)) (g : L → ℝ) :
      Tendsto (fun i => readout (x i).val g) U (𝓝 (readout x₀.val g)) :=
    ((Star.eval_cont (lam g)).tendsto x₀.val).comp (law_tendsto hx)
  have hbelow : Below d b μ₀.val ν₀.val := by
    intro g hg
    have h := le_of_tendsto_of_tendsto' ((hread hμ g).sub (hread hν g)) hsq fun i =>
      (e i).probe g hg
    linarith
  have hH : M.H μ₀.val = M.H ν₀.val := by
    have h₁ : Tendsto (fun i => M.H ((c i).nu hw).val-M.H (c i).mu.val) U
        (𝓝 (M.H ν₀.val-M.H μ₀.val)) :=
      ((M.H_cont.tendsto _).comp (law_tendsto hν)).sub
        ((M.H_cont.tendsto _).comp (law_tendsto hμ))
    have h₂ := tendsto_nhds_unique h₁ (squeeze_zero_norm (fun i => (e i).energy) hsq)
    linarith
  obtain ⟨z₁,z₂⟩ := errors_zero e hb.le hr.le hX
  have hst : Walk.Bounded M t μ₀.val ∨ Walk.Bounded M t ν₀.val := by
    rcases far with far|far
    · exact Or.inl (first_bounded hb hr e hX hAU hU ht ht0 hD hC₀.le hc hh₁ (by linarith)
        (by linarith) hR hκ far hμ)
    · exact Or.inr (second_bounded hb hr e hX hAU hU ht ht0 hD hC₀.le hc hh₁ hs far hν)
  have hEq : μ₀ = ν₀ := limit_unique hd hb hr hw' (fun i => (c i).time) (fun i => (c i).top) hD
    (fun i => (c i).mom) ht ht0 hμ hν z₁ z₂ hbelow hH
    (fun ε hε => potential_gap hb hr e hX hAU hD hT hC₀ hc hκ hω (hω₀.mono_left hU) j hε) hst
  have hstable : Walk.Bounded M t μ₀.val := hst.elim id fun h => by rwa [hEq]
  obtain ⟨z,hz,hz'⟩ := limit_interior hd hb.le hr hw (fun i => (c i).time) (fun i => (c i).top) hD
    (fun i => (c i).mom) hμ z₁
  by_cases hbd : ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), ρ i ≤ N*X i
  · obtain ⟨N,hN⟩ := hbd
    exact close_false hU hb.le hr.le e hA (Nat.cast_nonneg N) hN
  push Not at hbd
  have hratio : Tendsto (fun i => X i/ρ i) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    filter_upwards [hbd N] with i hi
    have hN₀ : (0:ℝ) < N := lt_trans (by positivity) hN
    have hρ₀ : 0 < ρ i := lt_trans (mul_pos hN₀ (hXp i)) hi
    rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (hXp i) hρ₀),div_lt_iff₀ hρ₀]
    rw [div_lt_iff₀ hε] at hN
    have h₁ := mul_lt_mul_of_pos_right hN (hXp i)
    have h₂ := mul_lt_mul_of_pos_left hi hε
    linarith
  have hpos : ∀ᶠ i in (U : Filter ℕ), 0 < ρ i := (hbd 0).mono fun i hi => by simpa using hi
  obtain ⟨i₀,hi₀⟩ := hpos.exists
  classical
  let φ : ℕ → ℕ := fun i => if 0 < ρ i then i else i₀
  have hφ : ∀ᶠ i in (U : Filter ℕ), φ i = i := hpos.mono fun i hi => ite_eq_left hi
  have hφp (i) : 0 < ρ (φ i) := by
    change 0 < ρ (if 0 < ρ i then i else i₀)
    split
    · next h => exact h
    · exact hi₀
  let S : Data M ℕ :=
    { Y := fun i => (c (φ i)).J
      fin := fun i => (c (φ i)).fin
      W := fun i => (c (φ i)).W
      τ := fun i => (c (φ i)).t
      pos := fun i => (c (φ i)).time
      x := fun i => (c (φ i)).mu
      y := fun i => (c (φ i)).nu hw }
  have hq {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ K*X i) :
      Tendsto (fun i => f i/ρ i) U (𝓝 0) := by
    have h := hratio.const_mul K
    rw [mul_zero] at h
    refine squeeze_zero (fun i => div_nonneg (hf i) (hρ i)) (fun i => ?_) h
    have h₁ := div_le_div_of_nonneg_right (hf' i) (hρ i)
    rwa [mul_div_assoc] at h₁
  have k₁ : Tendsto S.τ U (𝓝 t) := reindex (φ := φ) (f := fun i => (c i).t) hφ ht
  have k₂ : Tendsto S.x U (𝓝 μ₀) := reindex (φ := φ) (f := fun i => (c i).mu) hφ hμ
  have k₃ : Tendsto S.y U (𝓝 μ₀) := by
    have h : Tendsto S.y U (𝓝 ν₀) := reindex (φ := φ) (f := fun i => (c i).nu hw) hφ hν
    rwa [← hEq] at h
  have k₄ : Tendsto (fun i => S.left hd b r i/S.dist hd b r i) U (𝓝 0) :=
    reindex (φ := φ) (f := fun i => radius (errorMap M (c i).W (c i).time.le (c i).mu.val) hd b r/
      ρ i) hφ (hq (fun i => radius_nonneg _ hd hb.le hr.le) fun i => (e i).left)
  have k₅ : Tendsto (fun i => S.right hd b r i/S.dist hd b r i) U (𝓝 0) :=
    reindex (φ := φ) (f := fun i => radius (errorMap M (c i).W (c i).time.le
      ((c i).nu hw).val) hd b r/ρ i) hφ
      (hq (fun i => radius_nonneg _ hd hb.le hr.le) fun i => (e i).right)
  have k₆ : Tendsto (fun i => K*X (φ i)^2/S.dist hd b r i^2) U (𝓝 0) := by
    refine reindex (φ := φ) (f := fun i => K*X i^2/ρ i^2) hφ ?_
    have h := (hratio.pow 2).const_mul K
    rw [zero_pow (by norm_num),mul_zero] at h
    exact h.congr fun i => by ring
  have hclose : Close S U hd b r t μ₀ (fun i => K*X (φ i)^2) :=
    { pos := hφp
      time := k₁
      left := k₂
      right := k₃
      leftErr := k₄
      rightErr := k₅
      nonneg := fun i => by positivity
      small := k₆
      probe := fun i g hg => by
        have h := (e (φ i)).probe g hg
        change -(K*X (φ i)^2) ≤ readout ((c (φ i)).nu hw).val g-readout (c (φ i)).mu.val g
        change _ ≤ K*X (φ i)^2 at h
        linarith
      energy := fun i => (le_abs_self _).trans (e (φ i)).energy }
  exact hclose.false ht0 (by linarith) (by linarith) hr hs hw hz hz' hstable

end Contact
end Rate
end Visibility

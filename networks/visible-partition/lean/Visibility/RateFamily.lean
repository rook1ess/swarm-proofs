module
public import Visibility.RateConverge

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Path stability of the limit law on the side of the larger network. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r : ℝ}
  {U : Ultrafilter ℕ}

namespace Contact
variable {D T h₁ H₁ C₃ c₁ K C₀ t : ℝ} {I : Type u} [Fintype I] {R : I → Side L Bool}
variable {c : ℕ → Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁} {hd : 0 < d}
  {hw : ∀ a i, M.kernel a i ∈ Set.Icc d b}

theorem near_limit (hb : d < b) (hr : 1 < r) (hs : pathRate d b r < 1)
    (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) {ν₀ : M.Domain}
    (hν : Tendsto (fun i => (c i).nu hw) U (𝓝 ν₀)) {z : ℕ → ℝ}
    (hz : ∀ i, (c i).h/4 ≤ z i ∧ z i ≤ 3*(c i).h ∧ z i ≤ 1) :
    Tendsto (fun i => netLaw M (c i).W (simultaneous R) ((c i).n+1) (c i).t (z i)) U (𝓝 ν₀) := by
  apply law_identify hd hb
  intro g hg
  have h₁ : Tendsto (fun i => readout ((c i).nu hw).val g) U (𝓝 (readout ν₀.val g)) :=
    ((Star.eval_cont (lam g)).tendsto ν₀.val).comp (law_tendsto hν)
  let B := (1/(∫ y, leftWeight y ∂soft)+1/∫ y, rightWeight y ∂soft)*readCost d b r*(1+K)
  have h₂ : Tendsto (fun i => B*(c i).err hd hw r) U (𝓝 0) := by
    have h := hX.const_mul B
    rwa [mul_zero] at h
  have h₃ : Tendsto (fun i => readout (netLaw M (c i).W (simultaneous R) ((c i).n+1) (c i).t
      (z i)).val g-readout ((c i).nu hw).val g) U (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) h₂
    have h := near_readout (c i) hd hb.le hr hw hs (e i) hg (hz i).1 (hz i).2.1 (hz i).2.2
    rw [Real.norm_eq_abs]
    refine h.trans_eq ?_
    unfold B
    ring
  have h₄ := h₃.add h₁
  rw [zero_add] at h₄
  exact h₄.congr fun i => by ring

theorem tight_limit (hd₁ : d ≤ 1) (hb₁ : 1 ≤ b) (hb : d ≤ b) (hr : 1 ≤ r)
    (hR : ∀ i, Tuned d b (R i)) (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) (hh₁ : h₁ ≤ 1/8) {μ₀ : M.Domain}
    (hμ : Tendsto (fun i => (c i).mu) U (𝓝 μ₀)) {z : ℕ → ℝ}
    (hz : ∀ i, moment 1*(c i).h-moment 1*(c i).h^2 ≤ z i ∧
      z i ≤ moment 1*(c i).h+moment 1*(c i).h^2) :
    Tendsto (fun i => netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t (z i)) U (𝓝 μ₀) := by
  have hκ := moment_pos 1 (by norm_num)
  let lo := fun i => netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t
    (moment 1*(c i).h-moment 1*(c i).h^2)
  let hi := fun i => netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t
    (moment 1*(c i).h+moment 1*(c i).h^2)
  have hh (i) : (c i).h ≤ 1/8 := (c i).width.trans hh₁
  have hp (i) := (c i).strength
  have h₀ (i) : 0 ≤ moment 1*(c i).h-moment 1*(c i).h^2 := by
    have : moment 1*(c i).h-moment 1*(c i).h^2 = moment 1*(c i).h*(1-(c i).h) := by ring
    rw [this]
    exact mul_nonneg (mul_pos hκ (hp i)).le (by linarith [hh i])
  have hm (i) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
      Astra.Refines (netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t x).val
        (netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t y).val :=
    clock_mono M (c i).W (simultaneous R) (c i).small₃ (fun a j => (hw a j).2) hx hy
  have hs (i) : 0 ≤ moment 1*(c i).h^2 := by positivity
  obtain ⟨α,hα⟩ := domain_limit (U := U) lo
  obtain ⟨β,hβ⟩ := domain_limit (U := U) hi
  obtain ⟨ζ,hζ⟩ := domain_limit (U := U)
    (fun i => netLaw M (c i).W (simultaneous R) ((c i).m+1) (c i).t (z i))
  have hK : 0 ≤ K := (e 0).pos.le.trans (e 0).top
  have hH := strength_zero e hX
  have hav : (simultaneous R).average β.val ≤ (simultaneous R).average α.val := by
    have h₁ : Tendsto (fun i => (simultaneous R).average (hi i).val-
        (simultaneous R).average (lo i).val) U
        (𝓝 ((simultaneous R).average β.val-(simultaneous R).average α.val)) :=
      (((Star.eval_cont (costTest (simultaneous R))).tendsto β.val).comp (law_tendsto hβ)).sub
        (((Star.eval_cont (costTest (simultaneous R))).tendsto α.val).comp (law_tendsto hα))
    have h₂ := hH.const_mul (K*2*(K+2*b))
    rw [mul_zero] at h₂
    have h₃ := le_of_tendsto_of_tendsto' h₁ h₂ fun i => by
      have h₄ := (e i).tight (2*(c i).h) (by linarith [hp i]) (by linarith [hh i])
      have e₁ : moment 1*(2*(c i).h)*(c i).h/2 = moment 1*(c i).h^2 := by ring
      rw [e₁] at h₄
      have h₅ : K*(2*(c i).h)*((c i).err hd hw r+(c i).gapSize hd hw r) ≤
          K*(2*(c i).h)*(K+2*b) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (e i).top (gap_cap hd hb hr _ _))
        have := (hp i).le
        positivity
      change (simultaneous R).average (hi i).val-(simultaneous R).average (lo i).val ≤ _ at h₄
      linarith
    linarith
  have hαβ : α = β := clock_strict hd hd₁ hb₁ hR
    (refines_limit hα hβ fun i => hm i (h₀ i) (by linarith [hs i])) hav
  have h₁ : μ₀ = α := by
    apply Subtype.ext
    apply Astra.Refines.antisymm
    · have h₂ := refines_limit hμ hβ fun i => hm i (c i).strength_pos.le (by linarith [hs i])
      rwa [← hαβ] at h₂
    · exact refines_limit hα hμ fun i => hm i (h₀ i) (by linarith [hs i])
  have h₃ : ζ = α := by
    apply Subtype.ext
    apply Astra.Refines.antisymm
    · have h₂ := refines_limit hζ hβ fun i => hm i ((h₀ i).trans (hz i).1) (hz i).2
      rwa [← hαβ] at h₂
    · exact refines_limit hα hζ fun i => hm i (h₀ i) (hz i).1
  rw [h₁,← h₃]
  exact hζ

theorem errors_zero (e : ∀ i, Estimates (c i) hd hw r K) (hb : d ≤ b) (hr : 1 ≤ r)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) :
    Tendsto (fun i => radius (errorMap M (c i).W (c i).time.le (c i).mu.val) hd b r) U (𝓝 0) ∧
    Tendsto (fun i => radius (errorMap M (c i).W (c i).time.le ((c i).nu hw).val) hd b r) U
      (𝓝 0) := by
  have h := hX.const_mul K
  rw [mul_zero] at h
  exact ⟨squeeze_zero (fun _ => radius_nonneg _ hd hb hr) (fun i => (e i).left) h,
    squeeze_zero (fun _ => radius_nonneg _ hd hb hr) (fun i => (e i).right) h⟩

theorem sizes_large (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) (N₀ : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), N₀ ≤ (c i).m ∧ N₀ ≤ (c i).n := by
  have h := scale_zero e hX
  have hp : (0:ℝ) < 1/((N₀+1:ℕ):ℝ) := by positivity
  filter_upwards [h.eventually_lt_const hp] with i hi
  have key {k : ℕ} (hk : 1/((k+1:ℕ):ℝ) ≤ (c i).q^8) : N₀ ≤ k := by
    have h₁ := hk.trans_lt hi
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h₁
    have h₂ : N₀+1 < k+1 := by exact_mod_cast h₁
    omega
  exact ⟨key (c i).count₁,key (c i).count₂⟩

section bounded
variable (hb : d < b) (hr : 1 < r) (e : ∀ i, Estimates (c i) hd hw r K)
  (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) (hA : Tendsto (fun i => (c i).A) U atTop)
  (hU : (U : Filter ℕ) ≤ atTop) (ht : Tendsto (fun i => (c i).t) U (𝓝 t)) (ht₀ : 0 < t)
  (hD : 0 < D) (hC₀ : 0 ≤ C₀) (hc : WindowControl.{0} M R hd hw C₀ D T 1 r) (hh₁ : h₁ ≤ 1/8)

include hb hr e hX hA hU ht ht₀ hD hC₀ hc hh₁

theorem second_bounded (hs : pathRate d b r < 1)
    (far : ∀ i, 1/(((c i).n+1:ℕ):ℝ) ≤ (c i).q^(32*(i+1))) {ν₀ : M.Domain}
    (hν : Tendsto (fun i => (c i).nu hw) U (𝓝 ν₀)) : Walk.Bounded M t ν₀.val := by
  have hh (i) : (c i).h ≤ 1/8 := (c i).width.trans hh₁
  have hp (i) := (c i).strength
  obtain ⟨u,hu,hu'⟩ := limit_interior hd hb.le hr hw (fun i => (c i).time) (fun i => (c i).top) hD
    (fun i => (c i).mom) hν (errors_zero e hb.le hr.le hX).2
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hc
  have hH := strength_zero e hX
  refine far_bounded (fun i => (c i).W) (R := R) (N := fun i => (c i).n+1) hd hb hr hw hD
    (fun i => (c i).mom) (fun i => (c i).time) (fun i => (c i).top) ht ht₀
    (fun i => (c i).small₄) hC₀ hU ?_ (a := fun i => (c i).h/4) (a' := fun i => 2*(c i).h)
    (l := fun i => (c i).h/8) (fun i => by linarith [hp i]) (fun i => by linarith [hp i])
    (fun i => by linarith [hp i]) (fun i => by linarith [hh i]) ?_ ?_ ?_ ?_ hu hu'
  · filter_upwards [sizes_large e hX N₀] with i hi z s h₁ h₂ h₃
    exact hN ((c i).n+1) (by omega) (c i).t (c i).time (c i).top (c i).small₄ (c i).W (c i).mom
      z s h₁ h₂ h₃
  · have h := hH.const_mul (2+1/8)
    rw [mul_zero] at h
    exact h.congr fun i => by ring
  · have h₁ := (scale_zero e hX).eventually_lt_const (by positivity : (0:ℝ) < (1/8)^3)
    filter_upwards [h₁,scale_strength hb.le hr.le e hA] with i hi hq
    apply far_power (c i).scale (by norm_num : (0:ℝ) < 1/8) _ hi.le (far i)
    have h₂ : (c i).q^8 ≤ (c i).q^4 := pow_le_pow_of_le_one (c i).scale.le (c i).one (by norm_num)
    linarith
  · intro z hz
    exact near_limit hb hr hs e hX hν fun i =>
      ⟨(hz i).1,by linarith [(hz i).2,hp i],by linarith [(hz i).2,hh i]⟩
  · intro z hz
    exact near_limit hb hr hs e hX hν fun i =>
      ⟨by linarith [(hz i).1,hp i],by linarith [(hz i).2,hp i],by linarith [(hz i).2,hh i]⟩

theorem first_bounded (hd₁ : d ≤ 1) (hb₁ : 1 ≤ b) (hR : ∀ i, Tuned d b (R i))
    (hκ : moment 1*h₁ ≤ 1/2)
    (far : ∀ i, 1/(((c i).m+1:ℕ):ℝ) ≤ (c i).q^(32*(i+1))) {μ₀ : M.Domain}
    (hμ : Tendsto (fun i => (c i).mu) U (𝓝 μ₀)) : Walk.Bounded M t μ₀.val := by
  have hκ₀ := moment_pos 1 (by norm_num)
  have hh (i) : (c i).h ≤ 1/8 := (c i).width.trans hh₁
  have hp (i) := (c i).strength
  have hκh (i) : moment 1*(c i).h ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (c i).width hκ₀.le).trans hκ
  have hq (i) : 0 < moment 1*(c i).h := mul_pos hκ₀ (hp i)
  have hs (i) : moment 1*(c i).h^2 = moment 1*(c i).h*(c i).h := by ring
  have hs' (i) : 0 < moment 1*(c i).h*(c i).h := mul_pos (hq i) (hp i)
  have hs'' (i) : moment 1*(c i).h*(c i).h ≤ moment 1*(c i).h*(1/8) :=
    mul_le_mul_of_nonneg_left (hh i) (hq i).le
  obtain ⟨u,hu,hu'⟩ := limit_interior hd hb.le hr hw (fun i => (c i).time) (fun i => (c i).top) hD
    (fun i => (c i).mom) hμ (errors_zero e hb.le hr.le hX).1
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hc
  have hH := strength_zero e hX
  refine far_bounded (fun i => (c i).W) (R := R) (N := fun i => (c i).m+1) hd hb hr hw hD
    (fun i => (c i).mom) (fun i => (c i).time) (fun i => (c i).top) ht ht₀
    (fun i => (c i).small₃) hC₀ hU ?_ (a := fun i => moment 1*(c i).h-moment 1*(c i).h^2)
    (a' := fun i => moment 1*(c i).h+moment 1*(c i).h^2/2)
    (l := fun i => moment 1*(c i).h^2/4) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_ hu hu'
  · filter_upwards [sizes_large e hX N₀] with i hi z s h₁ h₂ h₃
    exact hN ((c i).m+1) (by omega) (c i).t (c i).time (c i).top (c i).small₃ (c i).W (c i).mom
      z s h₁ h₂ h₃
  · rw [hs];linarith [hs' i]
  · rw [hs];linarith [hs'' i,hq i]
  · rw [hs];linarith [hs' i]
  · rw [hs];linarith [hs'' i,hκh i]
  · have h := (hH.const_mul (moment 1)).add ((hH.pow 2).const_mul (moment 1*(3/4)))
    rw [zero_pow (by norm_num),mul_zero,mul_zero,add_zero] at h
    exact h.congr fun i => by ring
  · have hκ' : 0 < moment 1/4 := by positivity
    have h₁ := (scale_zero e hX).eventually_lt_const (by positivity : (0:ℝ) < (moment 1/4)^3)
    filter_upwards [h₁,scale_strength hb.le hr.le e hA] with i hi hq'
    apply far_power (c i).scale hκ' _ hi.le (far i)
    have h₂ : (c i).q^8 ≤ (c i).h^2 := by
      have h₃ := pow_le_pow_left₀ (by have := (c i).scale;positivity) hq' 2
      rwa [← pow_mul] at h₃
    have h₃ := mul_le_mul_of_nonneg_left h₂ hκ'.le
    linarith
  · intro z hz
    exact tight_limit hd₁ hb₁ hb.le hr.le hR e hX hh₁ hμ fun i =>
      ⟨(hz i).1,by have := (hz i).2;rw [hs] at this ⊢;linarith [hs' i]⟩
  · intro z hz
    exact tight_limit hd₁ hb₁ hb.le hr.le hR e hX hh₁ hμ fun i =>
      ⟨by have := (hz i).1;rw [hs] at this ⊢;linarith [hs' i],
        by have := (hz i).2;rw [hs] at this ⊢;linarith [hs' i]⟩

end bounded
end Contact
end Rate
end Visibility

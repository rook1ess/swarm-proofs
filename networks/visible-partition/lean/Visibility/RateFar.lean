module
public import Visibility.RateBounded
public import Visibility.RateStrict
public import Visibility.RateEstimates

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
On the side of the much larger network there are strengths at which the window is
smaller than every power of the scale. Two of them give path stability.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u

section quiet
variable {v v₁ v₂ : ℝ → ℝ} {B a l s N : ℝ}

/-- A point in an interval where the curvature and one symmetric increment are controlled. -/
theorem quiet_point (p : Price v v₁ v₂ B) (hs : 0 < s) (hsa : s ≤ a) (hl : 0 < l) :
    ∃ z ∈ Set.Icc a (a+l), v₂ z ≤ 2*B/l ∧ v₁ (z+s)-v₁ (z-s) ≤ 2*s*(2*B/l) := by
  have hB := p.nonneg
  let F := fun z => v₁ z+(v (z+s)-v (z-s))/(2*s)
  let F' := fun z => v₂ z+(v₁ (z+s)-v₁ (z-s))/(2*s)
  have hd {z : ℝ} (hz : a ≤ z) : HasDerivAt F (F' z) z := by
    have h₀ : 0 ≤ z-s := by linarith
    have h₁ : 0 ≤ z := by linarith
    exact (p.second z h₁).add ((((p.first (z+s) (by linarith)).comp_add_const z s).sub
      ((p.first (z-s) h₀).comp_sub_const z s)).div_const (2*s))
  have hr {z : ℝ} (hz : a ≤ z) : v (z+s)-v (z-s) ∈ Set.Icc 0 (2*s*B) := by
    have h₀ : 0 ≤ z-s := by linarith
    have h₁ : 0 ≤ z+s := by linarith
    have h₂ := p.tangent (a := z-s) (c := z+s) h₀ h₁
    have h₃ := p.tangent (a := z+s) (c := z-s) h₁ h₀
    have h₄ := p.high (z+s) h₁
    have h₅ := p.low (z-s) h₀
    have h₆ : v₁ (z+s)*s ≤ B*s := mul_le_mul_of_nonneg_right h₄ hs.le
    have h₇ : 0 ≤ v₁ (z-s)*s := mul_nonneg h₅ hs.le
    constructor <;> nlinarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F F' (show a < a+l by linarith)
    (fun x hx => (hd hx.1).continuousAt.continuousWithinAt) (fun x hx => hd hx.1.le)
  have hz₀ : 0 ≤ z-s := by linarith [hz.1]
  have hz₁ : 0 ≤ z := by linarith
  have hsl : F' z ≤ 2*B/l := by
    rw [he]
    have h₁ := hr (z := a+l) (by linarith)
    have h₂ := hr (z := a) le_rfl
    have h₃ := p.high (a+l) (by linarith)
    have h₄ := p.low a (by linarith)
    have h₅ : (v (a+l+s)-v (a+l-s))/(2*s) ≤ B := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h₁.2]
    have h₆ : 0 ≤ (v (a+s)-v (a-s))/(2*s) := div_nonneg h₂.1 (by positivity)
    have h₇ : a+l-a = l := by ring
    rw [h₇]
    apply div_le_div_of_nonneg_right _ hl.le
    change v₁ (a+l)+(v (a+l+s)-v (a+l-s))/(2*s)-(v₁ a+(v (a+s)-v (a-s))/(2*s)) ≤ 2*B
    linarith
  have hc := p.curve z hz₁
  have hm := p.mono (a := z-s) (c := z+s) hz₀ (by linarith)
  have hq : 0 ≤ (v₁ (z+s)-v₁ (z-s))/(2*s) := div_nonneg (by linarith) (by positivity)
  change v₂ z+(v₁ (z+s)-v₁ (z-s))/(2*s) ≤ _ at hsl
  refine ⟨z,⟨hz.1.le,hz.2.le⟩,by linarith,?_⟩
  have h₁ : (v₁ (z+s)-v₁ (z-s))/(2*s) ≤ 2*B/l := by linarith
  rw [div_le_iff₀ (by positivity)] at h₁
  linarith

def quietCap (B : ℝ) := √(1+2*B)+(4*B)^2+(1+4*B)

theorem quietCap_nonneg (hB : 0 ≤ B) : 0 ≤ quietCap B := by unfold quietCap;positivity

/-- At such a point the window is as small as a prescribed power of the scale. -/
theorem quiet_window (p : Price v v₁ v₂ B) (hl : 0 < l) (hl₁ : l ≤ 1) (hla : l ≤ a) (hN : 0 < N)
    {j : ℕ} (hj : 1/N ≤ l^(3*(j+1))) :
    ∃ z ∈ Set.Icc a (a+l), window v₁ v₂ N z (l^(j+1)) ≤ quietCap B*l^j := by
  have hB := p.nonneg
  have hs : 0 < l^(j+1) := pow_pos hl _
  have hsl : l^(j+1) ≤ l := by
    have := pow_le_pow_of_le_one hl.le hl₁ (show 1 ≤ j+1 by omega)
    rwa [pow_one] at this
  obtain ⟨z,hz,h₁,h₂⟩ := quiet_point p hs (hsl.trans hla) hl
  refine ⟨z,hz,?_⟩
  have hz₀ : 0 ≤ z-l^(j+1) := by linarith [hz.1]
  have hc := p.curve z (by linarith)
  have hm := p.mono (a := z-l^(j+1)) (c := z+l^(j+1)) hz₀ (by linarith)
  let P := l^j
  have hP : 0 < P := pow_pos hl _
  have hP₁ : P ≤ 1 := pow_le_one₀ hl.le hl₁
  let D := v₁ (z+l^(j+1))-v₁ (z-l^(j+1))
  have hD₀ : 0 ≤ D := sub_nonneg.mpr hm
  have hD : D ≤ 4*B*P := by
    apply h₂.trans_eq
    unfold P
    rw [pow_succ]
    field_simp
    ring
  have e₁ : l^(3*(j+1)) = P^3*l^3 := by unfold P;rw [← pow_mul,← pow_add];ring_nf
  rw [e₁] at hj
  have hs' : l^(j+1) = P*l := pow_succ _ _
  have t₁ : √((1+v₂ z)/N) ≤ √(1+2*B)*P := by
    rw [← Real.sqrt_sq hP.le,← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h₃ : (1+v₂ z)/N = (1+v₂ z)*(1/N) := by ring
    rw [h₃]
    calc
      _ ≤ (1+2*B/l)*(P^3*l^3) := mul_le_mul (by linarith) hj (by positivity) (by positivity)
      _ = (l+2*B)*(P^2*(P*l^2)) := by field_simp
      _ ≤ (1+2*B)*(P^2*1) := by
        have h₄ : P*l^2 ≤ 1 := (mul_le_mul hP₁ (pow_le_one₀ hl.le hl₁) (by positivity) zero_le_one).trans_eq (one_mul 1)
        gcongr
      _ = _ := by ring
  have t₂ : D^2 ≤ (4*B)^2*P := by
    calc
      _ ≤ (4*B*P)^2 := pow_le_pow_left₀ hD₀ hD 2
      _ = (4*B)^2*(P*P) := by ring
      _ ≤ (4*B)^2*(P*1) := by gcongr
      _ = _ := by ring
  have t₃ : (l^(j+1)+D)/(N*(l^(j+1))^2) ≤ (1+4*B)*P := by
    have h₃ : (l^(j+1)+D)/(N*(l^(j+1))^2) = (l^(j+1)+D)*(1/N)/(P*l)^2 := by
      rw [hs'];field_simp
    rw [h₃,div_le_iff₀ (by positivity),hs']
    calc
      _ ≤ (P*1+4*B*P)*(P^3*l^3) := by gcongr
      _ = (1+4*B)*P*((P*l)^2*(P*l)) := by ring
      _ ≤ (1+4*B)*P*((P*l)^2*1) := by
        have h₄ : P*l ≤ 1 := (mul_le_mul hP₁ hl₁ hl.le zero_le_one).trans_eq (one_mul 1)
        gcongr
      _ = _ := by ring
  change √((1+v₂ z)/N)+(D^2+(l^(j+1)+D)/(N*(l^(j+1))^2)) ≤ quietCap B*P
  unfold quietCap
  linarith

end quiet

section points
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r t T D C₀ : ℝ}
  {I : Type u} [Fintype I] {R : I → Side L Bool} {U : Ultrafilter ℕ} {J : ℕ → Type}
  [∀ i, Fintype (J i)] (W : ∀ i, Side L (J i)) {N : ℕ → ℕ} [∀ i, NeZero (N i)] {τ : ℕ → ℝ}

/-- The law of a finite network as a point of the compact space of laws. -/
def netLaw (M : SBM L) {J : Type} [Fintype J] (W : Side L J) {Z : Type*} [Fintype Z] (H : Side L Z)
    (n : ℕ) [NeZero n] (t z : ℝ) : M.Domain :=
  ⟨clockLaw M W H n t z,clock_prior M W H _ _ _⟩

theorem net_defect {J : Type} [Fintype J] (W : Side L J) {n : ℕ} [NeZero n] {z : ℝ}
    (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (ht : 0 < t) (hz : 0 ≤ z) :
    Ordered.defect M W (simultaneous R) ht.le hd b r (netLaw M W (simultaneous R) n t z) z ^ 2 ≤
      clockLoss M W (simultaneous R) sm hu ht z hd r := by
  have hq := ReplicaMetric.clock_dispersion_nonneg M W (simultaneous R) sm hu hz hd hb hr
  change radius (clockResidual M W (simultaneous R) n ht.le z) hd b r ^ 2 ≤ |_|+(_+_)
  have := abs_nonneg (clockSlope M W (simultaneous R) n t z-
    M.H (clockLaw M W (simultaneous R) n t z))
  linarith only [this,hq]

theorem far_bounded (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hD : 0 < D)
    (hW : ∀ i, MomentBound (W i) D) (hτ : ∀ i, 0 < τ i) (hT : ∀ i, τ i ≤ T)
    (ht : Tendsto τ U (𝓝 t)) (ht₀ : 0 < t) (sm : ∀ i, Small (τ i/N i) b) (hC₀ : 0 ≤ C₀)
    (hU : (U : Filter ℕ) ≤ atTop)
    (hwin : ∀ᶠ i in (U : Filter ℕ), ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ 1 →
      clockLoss M (W i) (simultaneous R) (sm i) (fun a j => (hw a j).2) (hτ i) z hd r ≤
        C₀*windowSize M (W i) (simultaneous R) (sm i) (fun a j => (hw a j).2) z s)
    {a a' l : ℕ → ℝ} (hl : ∀ i, 0 < l i) (hla : ∀ i, l i ≤ a i) (haa : ∀ i, a i+2*l i ≤ a' i)
    (ha₁ : ∀ i, a' i+l i ≤ 1) (hl₀ : Tendsto (fun i => a' i+l i) U (𝓝 0))
    (hN : ∀ᶠ i in (U : Filter ℕ), 1/(N i:ℝ) ≤ l i^(3*(i+1))) {ξ : M.Domain}
    (hA : ∀ z : ℕ → ℝ, (∀ i, z i ∈ Set.Icc (a i) (a i+l i)) →
      Tendsto (fun i => netLaw M (W i) (simultaneous R) (N i) (τ i) (z i)) U (𝓝 ξ))
    (hA' : ∀ z : ℕ → ℝ, (∀ i, z i ∈ Set.Icc (a' i) (a' i+l i)) →
      Tendsto (fun i => netLaw M (W i) (simultaneous R) (N i) (τ i) (z i)) U (𝓝 ξ))
    {u : Msg L} (hu : u ∈ ξ.val.toMeasure.support) (hu' : Interior u) :
    Walk.Bounded M t ξ.val := by
  let H := simultaneous R
  have hub (x y) : M.kernel x y ≤ b := (hw x y).2
  let B := markCap H
  have hB : 0 ≤ B := norm_nonneg _
  let C₁ := C₀*quietCap B
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ (quietCap_nonneg hB)
  let good := fun i => (∀ z s : ℝ, 0 < s → s ≤ z → z ≤ 1 →
      clockLoss M (W i) H (sm i) hub (hτ i) z hd r ≤
        C₀*windowSize M (W i) H (sm i) hub z s) ∧ 1/(N i:ℝ) ≤ l i^(3*(i+1))
  have hgood : ∀ᶠ i in (U : Filter ℕ), good i := hwin.and hN
  have hl₁ (i) : l i ≤ 1 := by linarith [hla i,haa i,ha₁ i,hl i]
  have key (i : ℕ) (e : ℝ) (he : l i ≤ e) (he' : e+l i ≤ 1) :
      ∃ z ∈ Set.Icc e (e+l i), good i →
        Ordered.defect M (W i) H (hτ i).le hd b r (netLaw M (W i) H (N i) (τ i) z) z ^ 2 ≤
          C₁*l i^i := by
    by_cases hg : good i
    · obtain ⟨z,hz,hq⟩ := quiet_window (clock_price M (W i) H (sm i) hub) (hl i) (hl₁ i) he
        (count_pos (N i)) hg.2
      refine ⟨z,hz,fun _ => ?_⟩
      have hz₀ : 0 < z := (hl i).trans_le (he.trans hz.1)
      have hs₁ : l i^(i+1) ≤ z := by
        have h₁ := pow_le_pow_of_le_one (hl i).le (hl₁ i) (show 1 ≤ i+1 by omega)
        rw [pow_one] at h₁
        exact h₁.trans (he.trans hz.1)
      apply (net_defect (W i) hd hb.le hr.le (sm i) hub (hτ i) hz₀.le).trans
      apply (hg.1 z (l i^(i+1)) (pow_pos (hl i) _) hs₁ (hz.2.trans he')).trans
      unfold C₁
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq hC₀
    · exact ⟨e,⟨le_rfl,by linarith [hl i]⟩,fun h => absurd h hg⟩
  choose s hs hs' using fun i => key i (a i) (hla i) (by linarith [haa i,ha₁ i,hl i])
  choose z hz hz' using fun i => key i (a' i) (by linarith [haa i,hla i,hl i]) (ha₁ i)
  have hgap (i) : l i ≤ z i-s i := by linarith [(hs i).2,(hz i).1,haa i]
  have hs₀ (i) : 0 ≤ s i := (hl i).le.trans ((hla i).trans (hs i).1)
  have hzl (i) : z i ≤ a' i+l i := (hz i).2
  have hlz : Tendsto l U (𝓝 0) := by
    refine squeeze_zero (fun i => (hl i).le) (fun i => ?_) hl₀
    linarith [haa i,hla i,hl i]
  refine stable_limit W H (simultaneous_reveals R) hd hb hr hw hD hW hτ hT ht ht₀
    (x := fun i => netLaw M (W i) H (N i) (τ i) (s i))
    (y := fun i => netLaw M (W i) H (N i) (τ i) (z i)) (s := s) (z := z)
    (fun i => clock_mono M (W i) H (sm i) hub (hs₀ i) (by linarith [hgap i,hl i])) hs₀
    (fun i => by linarith [hgap i,hl i]) (fun i => (hzl i).trans (ha₁ i)) ?_ ?_
    (hA s hs) (hA' z hz) hu hu'
  · refine squeeze_zero (fun i => by linarith [hgap i,hl i]) (fun i => ?_) hl₀
    linarith [hzl i,hs₀ i]
  · intro m
    have h₁ : ∀ᶠ i in (U : Filter ℕ), 2*√C₁*l i < 1 := by
      have h₂ := hlz.const_mul (2*√C₁)
      rw [mul_zero] at h₂
      exact h₂.eventually_lt_const one_pos
    filter_upwards [hgood,hU (eventually_ge_atTop (2*m+2)),h₁] with i hg hi h₁
    have hp : C₁*l i^i ≤ (√C₁*l i^(m+1))^2 := by
      rw [mul_pow,Real.sq_sqrt hC₁,← pow_mul]
      apply mul_le_mul_of_nonneg_left _ hC₁
      exact pow_le_pow_of_le_one (hl i).le (hl₁ i) (by omega)
    have hn : 0 ≤ √C₁*l i^(m+1) := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hl i).le _)
    have h₂ := (le_abs_self _).trans (abs_le_of_sq_le_sq ((hs' i hg).trans hp) hn)
    have h₃ := (le_abs_self _).trans (abs_le_of_sq_le_sq ((hz' i hg).trans hp) hn)
    have h₄ : l i^m ≤ (z i-s i)^m := pow_le_pow_left₀ (hl i).le (hgap i) m
    have h₅ : 2*(√C₁*l i^(m+1)) ≤ l i^m := by
      have h₆ := mul_le_mul_of_nonneg_right h₁.le (pow_nonneg (hl i).le m)
      rw [pow_succ]
      linarith
    linarith

end points
end Rate
end Visibility

module
public import Visibility.WindowControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The one-vertex increment from below. The old graph has the density that keeps the
parameter of every edge, so the increment is exactly one predictive entropy.
-/
namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

open MarkFlow Visibility.Star
variable {R C r ε c : ℝ}
universe v

/-- The functional that is compared, before the term linear in the density is removed. -/
def rootFamily (R C : ℝ) (x : SiteIndex L R C × Law L) :=
  siteFamily M R C x+x.1.1.val*M.H x.2

omit [DecidableEq L] in
theorem root_family_cont (R C : ℝ) : Continuous (rootFamily M R C) :=
  (site_family_cont M R C).add ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_fst)).mul (M.H_cont.comp continuous_snd))

omit [DecidableEq L] in
theorem root_value {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) R) (hW : MomentBound W C) (μ : Law L) :
    W.adjustedSite M t μ = rootFamily M R C ((⟨t,ht⟩,W.signalPoint hW),μ)+W.offset M := by
  have h := W.site_value M ht hW μ
  rw [adjustedPotential] at h
  rw [rootFamily]
  dsimp only
  linarith only [h]

omit [DecidableEq L] in
theorem root_penalty (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s t : Set.Icc (0:ℝ) R) (x : Signals L C) (μ ν : Law L),
    |rootFamily M R C ((s,x),μ)-rootFamily M R C ((t,x),ν)| ≤
      ε+B*(|s.val-t.val|+radius (gap μ ν) hd b r ^ 2) := by
  let X := SiteIndex L R C × Set.Icc (0:ℝ) R × Law L × Law L
  let f := fun p : X => |rootFamily M R C (p.1,p.2.2.1)-
    rootFamily M R C ((p.2.1,p.1.2),p.2.2.2)|
  let g := fun p : X => |p.1.1.val-p.2.1.val|+radius (gap p.2.2.1 p.2.2.2) hd b r ^ 2
  have hf : Continuous f := by
    have hx := root_family_cont M R C
    unfold f
    exact ((hx.comp (continuous_fst.prodMk (by fun_prop))).sub
      (hx.comp (by fun_prop))).abs
  have hg : Continuous g := by
    exact Continuous.add (by fun_prop) (((gap_cont (L := L) hd hb hr).comp
      (continuous_snd.comp continuous_snd)).pow 2)
  have hz (p : X) (_ : p ∈ Set.univ) (he : g p = 0) : f p ≤ 0 := by
    obtain ⟨⟨s,x⟩,t,μ,ν⟩ := p
    change |s.val-t.val|+radius (gap μ ν) hd b r ^ 2 = 0 at he
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (sq_nonneg _)).mp he
    have hs : s = t := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h₁))
    have hu := separates hd hb hr.le (sq_eq_zero_iff.mp h₂)
    subst t
    subst ν
    simp [f]
  obtain ⟨B,hB,h⟩ := compact_penalty isClosed_univ hf hg
    (fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)) hz hε
  exact ⟨B,hB,fun s t x μ ν => h ((s,x),t,μ,ν) (Set.mem_univ _)⟩

theorem root_comparison (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ (s t : ℝ), s ∈ Set.Icc (0:ℝ) R → t ∈ Set.Icc (0:ℝ) R →
    ∀ (n : ℕ) [NeZero n] (Q : FiniteLaw (Labels n L))
      (P : FiniteLaw (Labels (n+1) L)) (μ : Law L), M.HasPrior μ →
      -W.adjustedSite M s (emp Q) ≤
        -(W.potential M t μ+t*M.H μ) + ε + B*(|s-t|+radius (gap (emp P) μ) hd b r ^ 2) +
          A*siteDist P Q := by
  obtain ⟨B,hb',hb''⟩ := root_penalty M R C hd hb hr (half_pos hε)
  obtain ⟨A,ha,ha'⟩ := shift_stable (root_family_cont M R C) (half_pos hε)
  refine ⟨A,B,ha,hb',?_⟩
  intro Y _ W hw s t hs ht n _ Q P μ hm
  let x := W.signalPoint hw
  let u := fun i => SBM.vertex i P
  let w := fun i => SBM.vertex i Q
  have hv := hb'' ⟨s,hs⟩ ⟨t,ht⟩ x (emp P) μ
  have hu := ha' n (⟨s,hs⟩,x) u w
  have hh : shiftDist u w ≤ siteDist P Q := by
    unfold shiftDist siteDist moveDist
    exact add_le_add (div_le_div_of_nonneg_right one_le_two (by positivity)) le_rfl
  have hc := (abs_le.mp hu).2
  have hg := (abs_le.mp hv).1
  have he : W.potential M t μ+t*M.H μ = W.adjustedSite M t μ := by
    rw [potential,W.adjusted_exact M ht.1 hm]
    ring
  rw [he,W.root_value M hs hw,W.root_value M ht hw]
  change -(rootFamily M R C ((⟨s,hs⟩,x),Star.pool w) + _) ≤ _
  rw [emp_as_pool P] at hg ⊢
  dsimp only [x,u,w] at hc hg ⊢
  linarith only [hc,hg,mul_le_mul_of_nonneg_left hh ha]

/-- The increment over one vertex dominates the root entropy at the mean law of the larger graph. -/
theorem star_lower (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hC : 0 ≤ C) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ), 0 < t → t ≤ R → Small (t/n) b →
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
      W.potential M t (averageLaw M W t (n+1))+t*M.H (averageLaw M W t (n+1)) ≤
      (W.graphPrice M t (M.iid (n+1))-W.graphPrice M (oldDensity n t) (M.iid n)) + ε +
        vertexError M n t b d ρ c C A B (W.meanDependence M t (n+1))
          (graphDispersion M W t (n+1) hd b r) := by
  obtain ⟨A,B,ha,hB,h⟩ := root_comparison.{v} M R C hd hb hr hε
  refine ⟨A,B,ha,hB,?_⟩
  intro n _ t ht ht' sm Y _ W hW
  let s := oldDensity n t
  let μ := averageLaw M W t (n+1)
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := old_pos ht hn
  have hl := old_lt ht n
  have hs' := sm.reduce (div_pos hs hn) (div_le_div_of_nonneg_right hl.le hn.le)
  have sm' : Small (t/((n+1:ℕ):ℝ)) b := by rw [← old_rate hn];exact hs'
  have hm := W.marked_increment M sm' (fun a i => (hw a i).2)
  have hq := W.mean_star M hs hd hs' hw hc hi h₂ hC hW
    (W.full_post_budget M ht hs' hd hp hw hρ)
  have h₂ := W.transfer_site M ht hd hs' hw hp hρ ha
    (a := -(W.potential M t μ+t*M.H μ) + ε+B*|s-t|) (B := B)
    (fun Q => -W.adjustedSite M s (emp Q))
    (fun P => radius (gap (emp P) μ) hd b r ^ 2)
    (fun Q P => by
      have hh := h W hW s t ⟨hs.le,hl.le.trans ht'⟩ ⟨ht.le,ht'⟩ n Q P μ
        (average_prior M W _ _)
      rw [mul_add,← add_assoc] at hh
      exact hh)
  have hneg : W.fullEval M (n := n) s (fun Q => -W.adjustedSite M s (emp Q)) =
      -W.fullEval M (n := n) s (fun Q => W.adjustedSite M s (emp Q)) := by
    have hh := W.full_mul M (n := n) s (-1) (fun Q => W.adjustedSite M s (emp Q))
    simpa only [neg_one_mul] using hh
  have ht₀ : 0 ≤ s*tangentCost (Fintype.card L) n d b t
      (burdenCap s b ρ (Fintype.card L) n (diagonalCost M s b) (W.meanDependence M t (n+1))) := by
    have hu := GraphKL.width_pos hd sm.hpos
    have hk := sm.hpos
    have he := GraphKL.cost_pos hd sm.hpos
    unfold tangentCost
    positivity
  dsimp only at h₂ hm hq
  rw [hneg] at h₂
  change _ ≤ _+ε+(B*(|s-t|+graphDispersion M W t (n+1) hd b r)+A*motionCost M s b d ρ n
    (W.meanDependence M t (n+1))+adjacentCost M n t b d ρ c C (W.meanDependence M t (n+1)))
  unfold adjacentCost graphDispersion
  dsimp only
  change _ ≤ W.graphPrice M t (M.iid (n+1))-W.graphPrice M s (M.iid n) + _ + _
  have hq' := (abs_le.mp hq).1
  unfold s μ at *
  linarith only [h₂,hm,hq',ht₀]

end Side

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {d b r : ℝ}
open MeasureTheory Pin SBM Astra.Binary Grow
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) {t : ℝ}
open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)
variable {D s z c ρ C ε : ℝ}

/-- The increment of the total price when the edge parameter is kept. -/
def starJump (n : ℕ) [NeZero n] (t z : ℝ) :=
  ((n+1:ℕ):ℝ)*priceGraph M W H (n+1) t z-n*priceGraph M W H n (oldDensity n t) z

theorem old_small (sm : Small (t/n) b) (ht : 0 < t) : Small (oldDensity n t/n) b := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [old_rate hn]
  exact nextSmall sm ht

omit [Nonempty L] [DecidableEq L] in
theorem star_jump_limit (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (ht : 0 < t) (hz : 0 ≤ z) :
    Tendsto (fun p =>
      (augmented W H (n+1) z p).graphPrice M t (M.iid (n+1)) -
      (augmented W H (n+1) z p).graphPrice M (oldDensity n t) (M.iid n))
      (𝓝[>] 0) (𝓝 (starJump M W H n t z)) :=
  (total_price_limit M (nextSmall sm ht) W H hu _ hz).sub
    (total_price_limit M (old_small sm ht) W H hu _ hz)

omit [Nonempty L] in
theorem pulse_star (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hp : 0 < ρ)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (hc : b ≤ c) (hi : d⁻¹ ≤ c) (h₂ : 2 ≤ c)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hH : MomentBound H C) (T U : ℝ) :
    let K := D*exp (U*C)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ) (ht : 0 < t), t ≤ T → ∀ sm : Small (t/n) b,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W D →
      ∀ z : ℝ, ∀ hz : 0 ≤ z, z ≤ U →
      let hs := nextSmall sm ht
      let hu := fun a i => (hw a i).2
      pulsePotential M W H t hz (clockLaw M W H (n+1) t z)+t*M.H (clockLaw M W H (n+1) t z) ≤
        starJump M W H n t z + ε +
          Side.vertexError M n t b d ρ c K A B (clockBurden M W H hs hu z)
            (clockDispersion M W H hs hu z hd r) := by
  intro K
  obtain ⟨A,B,ha,hb',h⟩ := Side.star_lower M T K hd hb hr hε hw hp hρ hc hi h₂
    (mul_nonneg hD (exp_pos _).le)
  refine ⟨A,B,ha,hb',?_⟩
  intro n _ t ht hT sm Y _ W hW z hz hU hs hu
  have hl := clock_law_limit M W H hs hu hz
  have hp' := pulse_potential_tends M W H (n+1) ht.le hz hl
  have hq := ((M.H_cont.tendsto _).comp hl).const_mul t
  have hh := (dependence_limit M hs W H hu hz).prodMk_nhds
    (clock_dispersion_limit M W H hs hu hz hd hb hr)
  have he := (Side.vertex_error_cont M (ρ := ρ) n t b d c K A B).continuousAt.tendsto.comp hh
  apply le_of_tendsto_of_tendsto (hp'.add hq)
    (((star_jump_limit M W H sm hu ht hz).add_const ε).add he)
  filter_upwards [augmented_moment (n := n+1) hH hC hW hz hU] with p hq
  exact h n t ht hT sm _ hq

end ReplicaMetric
end Visibility

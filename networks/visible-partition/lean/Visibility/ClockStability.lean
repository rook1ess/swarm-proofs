module
public import Visibility.PathStability

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

open Ordered MarkFlow
variable {p : Children L k} {r : Msg L} {i a : L × L}

variable {K : M.Domain → M.Domain} {x y : M.Domain}

/-- On this compact simplex, continuous observables determine the topology of
probability laws. This proof only needs their continuity and separation. -/
theorem continuous_law {X : Type*} [TopologicalSpace X] {P : X → Law L}
    (h : ∀ f : C(Msg L,ℝ), Continuous (fun a => Star.eval f (P a))) : Continuous P := by
  let Φ := fun μ : Law L => fun f : C(Msg L,ℝ) => Star.eval f μ
  have hc : Continuous Φ := continuous_pi fun f => Star.eval_cont f
  have hi : Function.Injective Φ := fun _ _ he => Star.ext_law fun f => congrFun he f
  have hg : Continuous (Φ ∘ P) := continuous_pi fun f => h f
  rw [continuous_iff_isClosed]
  intro S hS
  have he : P ⁻¹' S = (Φ ∘ P) ⁻¹' (Φ '' S) := by
    ext a
    change P a ∈ S ↔ (Φ ∘ P) a ∈ Φ '' S
    constructor
    · exact fun ha => ⟨P a, ha, rfl⟩
    · rintro ⟨b, hb, he⟩
      have hba : b = P a := hi he
      subst b
      exact hb
  rw [he]
  exact (hS.isCompact.image hc).isClosed.preimage hg

theorem line_joint (x : M.Domain) :
    Continuous (fun p : M.Domain × ℝ => onLine M x p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_law
  intro f
  have hclip : Continuous clip := by unfold clip;fun_prop
  have he (p : M.Domain × ℝ) : Star.eval f (chord x.val p.1.val p.2) =
      (1-clip p.2)*Star.eval f x.val + clip p.2*Star.eval f p.1.val :=
    chord_eval x.val p.1.val p.2 f.continuous
  change Continuous (fun p : M.Domain × ℝ => Star.eval f (chord x.val p.1.val p.2))
  simp_rw [he]
  exact ((continuous_const.sub (hclip.comp continuous_snd)).mul continuous_const).add
    ((hclip.comp continuous_snd).mul ((Star.eval_cont f).comp
      (continuous_subtype_val.comp continuous_fst)))

theorem line_self (x : M.Domain) (s : ℝ) : onLine M x x s = x := by
  apply Subtype.ext
  apply Star.ext_law
  intro f
  change Star.eval f (chord x.val x.val s) = Star.eval f x.val
  have he : Star.eval f (chord x.val x.val s) =
      (1-clip s)*Star.eval f x.val + clip s*Star.eval f x.val := chord_eval _ _ _ f.continuous
  rw [he]
  ring

theorem mean_continuous (hc : Continuous K) (x : M.Domain) :
    Continuous (meanLaw M hc x) := by
  apply continuous_law
  intro f
  have ht : Continuous (Function.uncurry fun (y : M.Domain) (s : ℝ) =>
      Star.eval f (trace M K x y s)) :=
    (Star.eval_cont f).comp (continuous_subtype_val.comp (hc.comp (line_joint M x)))
  simp_rw [mean_law_eval M hc]
  -- Uniform convergence on the compact time interval suffices here.
  let G : C(M.Domain × Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun p => Star.eval f (trace M K x p.1 p.2.val),
      ht.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hg : ∀ᶠ z in 𝓝 y, dist (G.curry z) (G.curry y) < ε :=
    Metric.tendsto_nhds.mp (G.curry.continuous.tendsto y) ε hε
  filter_upwards [hg] with z hz
  apply lt_of_le_of_lt _ hz
  unfold integralTest
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (trace_family M hc x z f)
    (trace_family M hc x y f)]
  have hbound : ∀ᵐ s ∂interval, ‖Star.eval f (trace M K x z s) -
      Star.eval f (trace M K x y s)‖ ≤ ‖G.curry z - G.curry y‖ := by
    filter_upwards [show ∀ᵐ s ∂interval, s ∈ Set.Icc (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Icc] with s hs
    exact (G.curry z - G.curry y).norm_coe_le_norm ⟨s, hs⟩
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound

theorem mean_self (hc : Continuous K) (hx : K x = x) : meanLaw M hc x x = x.val := by
  apply Star.ext_law
  intro f
  rw [mean_law_eval,integralTest]
  simp only [trace,line_self,hx,integral_const,probReal_univ,one_smul]

variable {I : Type*} {l : Filter I} [l.NeBot]

theorem bounded_at_limit (ht : 0 < t) (hc : Continuous K) (hx : K x = x)
    (hi : ∃ u ∈ x.val.toMeasure.support, Interior u) {P : I → M.Domain}
    (hp : Tendsto P l (𝓝 x)) (hb : ∀ᶠ n in l, Bounded M t (meanLaw M hc x (P n))) :
    Bounded M t x.val := by
  obtain ⟨u,hu,hu'⟩ := hi
  have hl : Tendsto (fun n => meanLaw M hc x (P n)) l (𝓝 (meanLaw M hc x x)) :=
    (mean_continuous M hc x).continuousAt.tendsto.comp hp
  rw [mean_self M hc hx] at hl
  exact Bounded.limit M ht hu hu' tendsto_const_nhds hl hb

variable [Nonempty L] [DecidableEq L]
variable {Y J : Type*} [Fintype Y] [Fintype J] (W : Side L Y) (H : Side L J) {s : ℝ}

/-- Any fixed point approximated from above by ordered fixed points for the
same clock admits the uniform bound, without a bound on the derivative of the
branch. In particular the rate of convergence of the fixed points is arbitrary. -/
theorem clock_right_bounded (ht : 0 ≤ t) (hs : 0 ≤ s) (hH : reveals H)
    (hx : clock M W H ht s x = x) {P : I → M.Domain} {z : I → ℝ}
    (hp : Tendsto P l (𝓝 x))
    (hz : ∀ᶠ n in l, s < z n ∧ clock M W H ht (z n) (P n) = P n ∧
      Astra.Refines x.val (P n).val) : Bounded M t x.val := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]
    exact Bounded.zero M _
  have hi := clock_interior M W H ht hs x
  rw [hx] at hi
  apply bounded_at_limit M h (clock_continuous M W H ht hs) hx hi hp
  filter_upwards [hz] with n hn
  exact clock_bounded M W H ht hs hn.1 hH hx hn.2.1 hn.2.2

theorem clock_right_stable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hH : reveals H) (hx : clock M W H ht s x = x)
    {P : I → M.Domain} {z : I → ℝ} (hp : Tendsto P l (𝓝 x))
    (hz : ∀ᶠ n in l, s < z n ∧ clock M W H ht (z n) (P n) = P n ∧
      Astra.Refines x.val (P n).val) : Stable M t x.val :=
  Bounded.stable M hd hw (clock_right_bounded M W H ht hs hH hx hp hz) ht

/-- Removes the explicit path stability input at the left endpoint under the
ordered right approximation property of the clock family. -/
theorem clock_right_unique (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (ht : 0 < t) (hs : 0 ≤ s) (hH : reveals H) (ho : Below d b x.val y.val)
    (hx : clock M W H ht.le s x = x) (hy : clock M W H ht.le s y = y)
    (hHxy : M.H x.val = M.H y.val)
    (hV : pulsePotential M W H t hs x.val = pulsePotential M W H t hs y.val)
    {P : I → M.Domain} {z : I → ℝ} (hp : Tendsto P l (𝓝 x))
    (hz : ∀ᶠ n in l, s < z n ∧ clock M W H ht.le (z n) (P n) = P n ∧
      Astra.Refines x.val (P n).val) : x = y := by
  have hi := clock_right_stable M W H hd (b := b) (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩)
    ht.le hs hH hx hp hz
  exact clock_unique M W hd hw ht ho H hs hx hy hHxy hV (Or.inl hi)

end Walk
end Visibility

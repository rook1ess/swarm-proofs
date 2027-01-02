module
public import Visibility.RateClose
public import Visibility.FamilyPenalty
public import Visibility.InteriorCarrier
public import Visibility.ClockIdentity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Limits along an ultrafilter of the message operators of varying experiments. Two
ordered limits of approximate fixed points with the same energy and ordered
potentials coincide as soon as one of them is bounded along paths.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u
variable {L : Type u} [Fintype L] {M : SBM L} {d b r C t T : ℝ}

section lines

theorem line_gap (μ ν : Law L) (s s' : ℝ) :
    gap (chord μ ν s) (chord μ ν s') = (clip s-clip s') • gap ν μ := by
  ext f
  change Star.eval f (chord μ ν s)-Star.eval f (chord μ ν s') =
    (clip s-clip s')*(Star.eval f ν-Star.eval f μ)
  have h₁ : Star.eval f (chord μ ν s) =
      (1-clip s)*Star.eval f μ+clip s*Star.eval f ν := chord_eval μ ν s f.continuous
  have h₂ : Star.eval f (chord μ ν s') =
      (1-clip s')*Star.eval f μ+clip s'*Star.eval f ν := chord_eval μ ν s' f.continuous
  rw [h₁,h₂]
  ring

/-- One test function is controlled by the norm up to a small error. -/
theorem test_penalty (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (f : C(Msg L,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ ν : Law L,
      |Star.eval f μ-Star.eval f ν| ≤ ε+B*radius (gap μ ν) hd b r := by
  have hf : Continuous fun p : Law L × Law L => |Star.eval f p.1-Star.eval f p.2| :=
    (((Star.eval_cont f).comp continuous_fst).sub ((Star.eval_cont f).comp continuous_snd)).abs
  obtain ⟨B,hB,h⟩ := compact_penalty isClosed_univ hf (Side.gap_cont (L := L) hd hb hr)
    (fun p _ => radius_nonneg _ hd hb hr.le) (fun p _ he => by
      have hh := separates hd hb hr.le he
      rw [hh,sub_self,abs_zero]) hε
  exact ⟨B,hB,fun μ ν => h (μ,ν) (Set.mem_univ _)⟩

end lines

section operators
variable {ι : Type*} {l : Filter ι} {A : ι → M.Domain → M.Domain} {K : M.Domain → M.Domain}

/-- Averages along a segment converge, for any filter, if the operators have one Lipschitz constant. -/
theorem line_limit (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hC : 0 ≤ C)
    (hL : ∀ i x y, radius (gap (A i x).val (A i y).val) hd b r ≤ C*radius (gap x.val y.val) hd b r)
    (hc : ∀ i, Continuous (A i)) (hK : Continuous K)
    (ha : ∀ x, Tendsto (fun i => A i x) l (𝓝 (K x))) (x y : M.Domain) (f : C(Msg L,ℝ)) :
    Tendsto (fun i => integralTest M (A i) x y f) l (𝓝 (integralTest M K x y f)) := by
  let X := Set.Icc (0:ℝ) 1
  let F : ι → X → ℝ := fun i s => Star.eval f (A i (onLine M x y s)).val
  let G : X → ℝ := fun s => Star.eval f (K (onLine M x y s)).val
  have hE : Equicontinuous F := by
    intro s₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨B,hB,h⟩ := test_penalty hd hb hr f (half_pos hε)
    let R := radius (gap y.val x.val) hd b r
    have hR : 0 ≤ R := radius_nonneg _ hd hb hr.le
    refine ⟨ε/2/(B*(C*(R+1))+1),by positivity,?_⟩
    intro s hs i
    have h₁ := h (A i (onLine M x y s₀)).val (A i (onLine M x y s)).val
    have h₂ := hL i (onLine M x y s₀) (onLine M x y s)
    have h₃ : radius (gap (onLine M x y s₀).val (onLine M x y s).val) hd b r ≤
        |(s₀:ℝ)-s| * R := by
      change radius (gap (chord x.val y.val s₀) (chord x.val y.val s)) hd b r ≤ _
      have e (v : X) : clip (v:ℝ) = v := clip_eq v.2.1 v.2.2
      rw [line_gap,e,e]
      exact radius_smul _ hd hb hr.le _
    replace h₂ := h₂.trans (mul_le_mul_of_nonneg_left h₃ hC)
    have h₄ : |(s₀:ℝ)-s| < ε/2/(B*(C*(R+1))+1) := by
      have : dist s s₀ = |(s:ℝ)-s₀| := rfl
      rw [this,abs_sub_comm] at hs
      exact hs
    rw [lt_div_iff₀ (by positivity)] at h₄
    rw [Real.dist_eq]
    have h₅ : B*radius (gap (A i (onLine M x y s₀)).val (A i (onLine M x y s)).val) hd b r ≤
        |(s₀:ℝ)-s| * (B*(C*(R+1))) := by
      have h₆ := mul_le_mul_of_nonneg_left h₂ hB.le
      have h₇ : 0 ≤ |(s₀:ℝ)-s| * (B*C) := by positivity
      nlinarith
    have h₈ := abs_nonneg ((s₀:ℝ)-s)
    nlinarith
  have hp : Tendsto F l (𝓝 G) := by
    rw [tendsto_pi_nhds]
    intro s
    exact (Star.eval_cont f).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp (ha _))
  have hu := (UniformFun.tendsto_iff_tendstoUniformly).mp
    ((hE.tendsto_uniformFun_iff_pi l G).mpr hp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  unfold integralTest
  rw [dist_eq_norm,← integral_sub (trace_family M (hc i) x y f) (trace_family M hK x y f)]
  have hbound : ∀ᵐ s ∂interval, ‖Star.eval f (trace M (A i) x y s)-
      Star.eval f (trace M K x y s)‖ ≤ ε/2 := by
    filter_upwards [show ∀ᵐ s ∂interval, s ∈ Set.Icc (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Icc] with s hs
    have hh := (hi ⟨s,hs⟩).le
    rw [dist_comm,dist_eq_norm] at hh
    exact hh
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbound

variable {V : M.Domain → ℝ} {B : ι → M.Domain → ℝ} {a : ι → ℝ} [l.NeBot]

theorem rule_limit (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hC : 0 ≤ C)
    (hL : ∀ i x y, radius (gap (A i x).val (A i y).val) hd b r ≤ C*radius (gap x.val y.val) hd b r)
    (hK : Continuous K) (hR : ∀ i, Rule M (a i) (A i) (B i)) (ht : Tendsto a l (𝓝 t))
    (ha : ∀ x, Tendsto (fun i => A i x) l (𝓝 (K x)))
    (hB : ∀ x y, Tendsto (fun i => B i y-B i x) l (𝓝 (V y-V x))) : Rule M t K V := by
  have hc (i) := (hR i).cont
  have hv (x) : Tendsto (fun i => (A i x).val) l (𝓝 (K x).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (ha x)
  refine ⟨hK,?_,?_⟩
  · intro x y
    have he := hB x y
    simp only [(hR _).site x y] at he
    exact tendsto_nhds_unique he (ht.mul ((line_limit hd hb hr hC hL hc hK ha x y
      (probeGap M x.val y.val)).sub_const _))
  intro x y f
  have he : Tendsto (fun i => gap (A i y).val (A i x).val f) l
      (𝓝 (gap (K y).val (K x).val f)) :=
    ((Star.eval_cont f).continuousAt.tendsto.comp (hv y)).sub
      ((Star.eval_cont f).continuousAt.tendsto.comp (hv x))
  simp only [(hR _).child x y f] at he
  exact tendsto_nhds_unique he (ht.mul (line_limit hd hb hr hC hL hc hK ha x y
    (childDiff M x.val y.val f)))

end operators

section sides
variable {J : Type*} [Fintype J] (W : Side L J)

theorem operator_gap (ht : 0 ≤ t) (x y : M.Domain) :
    gap (W.operator M ht x).val (W.operator M ht y).val = response M W ht x.val y.val := by
  have h₁ := error_gap M W ht x.property
  have h₂ := error_gap M W ht y.property
  have h₃ := error_difference M W ht x.val y.val
  rw [h₁,h₂] at h₃
  change gap (W.update M ht x.property) (W.update M ht y.property) = _
  have h₄ : gap (W.update M ht x.property) (W.update M ht y.property) = gap x.val y.val-
      (gap x.val (W.update M ht x.property)-gap y.val (W.update M ht y.property)) := by
    unfold gap
    abel
  rw [h₄,h₃]
  abel

theorem operator_lip (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t) (hT : t ≤ T) (x y : M.Domain) :
    radius (gap (W.operator M ht x).val (W.operator M ht y).val) hd b r ≤
      exp (T*2*b)*radius (gap x.val y.val) hd b r := by
  rw [operator_gap]
  apply (update_lip M W hd hb hr hw ht x.val y.val).trans
  apply mul_le_mul_of_nonneg_right _ (radius_nonneg _ hd hb hr)
  have hb₀ := hd.trans_le hb
  gcongr

end sides

section potentials
variable [DecidableEq L]

omit [DecidableEq L] in
/-- Potentials of all admissible experiments have one modulus of continuity. -/
theorem potential_near {D ε : ℝ} (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {J : Type} [Fintype J] (W : Side L J), MarkFlow.MomentBound W D →
      ∀ t ∈ Set.Icc (0:ℝ) T, ∀ x y : M.Domain,
        |W.potential M t x.val-W.potential M t y.val| ≤
          ε+B*radius (gap x.val y.val) hd b r ^ 2 := by
  obtain ⟨B,hB,h⟩ := Side.site_penalty M T D hd hb hr hε
  refine ⟨B,hB,?_⟩
  intro J _ W hW t ht x y
  have hh := h ⟨t,ht⟩ ⟨t,ht⟩ (W.signalPoint hW) x.val y.val
  dsimp only at hh
  rw [sub_self,abs_zero,zero_add] at hh
  rw [← W.potential_exact M ht.1 x.property,← W.potential_exact M ht.1 y.property,
    W.site_value M ht hW,W.site_value M ht hW,add_sub_add_right_eq_sub]
  exact hh

end potentials

section unique
variable [DecidableEq L] [Nonempty L] {ι : Type*} {U : Ultrafilter ι} {J : ι → Type}
  [∀ i, Fintype (J i)] {W : ∀ i, Side L (J i)} {D : ℝ} {τ : ι → ℝ}

omit [DecidableEq L] [Nonempty L] in
/-- Fixed points in the limit. -/
theorem fixed_limit (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hτ : ∀ i, 0 < τ i) (hT : ∀ i, τ i ≤ T)
    {x : ι → M.Domain} {x₀ : M.Domain} (hx : Tendsto x U (𝓝 x₀))
    (ex : Tendsto (fun i => radius (errorMap M (W i) (hτ i).le (x i).val) hd b r) U (𝓝 0)) :
    Tendsto (fun i => (W i).operator M (hτ i).le x₀) U (𝓝 x₀) := by
  have hv : Tendsto (fun i => (x i).val) U (𝓝 x₀.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  have h₁ := radius_weak hd hb hr hv
  have h₂ : Tendsto (fun i => radius (gap ((W i).operator M (hτ i).le x₀).val (x i).val) hd b r) U
      (𝓝 0) := by
    have hs := ex.add (h₁.const_mul (exp (T*2*b)))
    rw [mul_zero,add_zero] at hs
    refine squeeze_zero (fun _ => radius_nonneg _ hd hb hr.le) (fun i => ?_) hs
    have h₃ := operator_lip (W i) hd hb hr.le hw (hτ i).le (hT i) (x i) x₀
    have h₄ : gap ((W i).operator M (hτ i).le x₀).val (x i).val =
        -errorMap M (W i) (hτ i).le (x i).val+
          -(gap ((W i).operator M (hτ i).le (x i)).val ((W i).operator M (hτ i).le x₀).val) := by
      rw [error_gap M (W i) (hτ i).le (x i).property]
      change _ = -gap (x i).val ((W i).operator M (hτ i).le (x i)).val+_
      unfold gap
      abel
    rw [h₄]
    have h₅ (A : Dual L) : radius (-A) hd b r ≤ radius A hd b r := by
      have hh := radius_smul A hd hb hr.le (-1)
      have he : (-1:ℝ) • A = -A := by ext f;simp
      rwa [he,abs_neg,abs_one,one_mul] at hh
    have h₆ := radius_add hd hb hr.le (-errorMap M (W i) (hτ i).le (x i).val)
      (-(gap ((W i).operator M (hτ i).le (x i)).val ((W i).operator M (hτ i).le x₀).val))
    exact h₆.trans (add_le_add (h₅ _) ((h₅ _).trans h₃))
  have h₇ := weak_pair hd hb hr h₂ hv
  exact tendsto_subtype_rng.mpr h₇

omit [DecidableEq L] in
/-- The limit of approximate fixed points charges the interior of the simplex. -/
theorem limit_interior (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hτ : ∀ i, 0 < τ i) (hT : ∀ i, τ i ≤ T)
    (hD : 0 < D) (hW : ∀ i, MarkFlow.MomentBound (W i) D)
    {x : ι → M.Domain} {x₀ : M.Domain} (hx : Tendsto x U (𝓝 x₀))
    (ex : Tendsto (fun i => radius (errorMap M (W i) (hτ i).le (x i).val) hd b r) U (𝓝 0)) :
    ∃ z ∈ x₀.val.toMeasure.support, Interior z := by
  obtain ⟨a,ha,h⟩ := uniform_interior.{0,0} M T 0 hD
  have hl := fixed_limit hd hb hr hw hτ hT hx ex
  refine interior_limit ha (continuous_subtype_val.continuousAt.tendsto.comp hl)
    (Eventually.of_forall fun i => ?_)
  have hh := h (W i) (hW i) (Side.empty L) (τ i) (hτ i).le (hT i) 0 ⟨le_rfl,le_rfl⟩ x₀
  have he : (clock M (W i) (Side.empty L) (hτ i).le 0 x₀).val =
      ((W i).operator M (hτ i).le x₀).val := clock_bp_initial M (W i) _ (hτ i).le x₀.property
  rw [he] at hh
  exact hh

omit [DecidableEq L] in
theorem limit_unique (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b) (hτ : ∀ i, 0 < τ i) (hT : ∀ i, τ i ≤ T)
    (hD : 0 < D) (hW : ∀ i, MarkFlow.MomentBound (W i) D) (ht : Tendsto τ U (𝓝 t)) (ht₀ : 0 < t)
    {x y : ι → M.Domain} {x₀ y₀ : M.Domain} (hx : Tendsto x U (𝓝 x₀)) (hy : Tendsto y U (𝓝 y₀))
    (ex : Tendsto (fun i => radius (errorMap M (W i) (hτ i).le (x i).val) hd b r) U (𝓝 0))
    (ey : Tendsto (fun i => radius (errorMap M (W i) (hτ i).le (y i).val) hd b r) U (𝓝 0))
    (ho : Below d b x₀.val y₀.val) (hH : M.H x₀.val = M.H y₀.val)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι),
      (W i).potential M (τ i) (y i).val ≤ (W i).potential M (τ i) (x i).val+ε)
    (hs : Bounded M t x₀.val ∨ Bounded M t y₀.val) : x₀ = y₀ := by
  have hw' (i j) : M.kernel i j ∈ Set.Icc d b := ⟨(hw i j).1.le,(hw i j).2.le⟩
  let K := fun i => (W i).operator M (hτ i).le
  let V := fun i (z : M.Domain) => (W i).potential M (τ i) z.val
  let C := exp (T*2*b)
  have hC : 0 ≤ C := (exp_pos _).le
  have hL (i x y) : radius (gap (K i x).val (K i y).val) hd b r ≤ C*radius (gap x.val y.val) hd b r :=
    operator_lip (W i) hd hb.le hr.le hw' (hτ i).le (hT i) x y
  have : Nonempty M.Domain := ⟨x₀⟩
  let K₀ : M.Domain → M.Domain := fun z => (U.map fun i => K i z).lim
  have hK (z) : Tendsto (fun i => K i z) U (𝓝 (K₀ z)) := (U.map fun i => K i z).le_nhds_lim
  have hKv (z) : Tendsto (fun i => (K i z).val) U (𝓝 (K₀ z).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hK z)
  have hgap := Side.gap_cont (L := L) hd hb.le hr
  have hL₀ (z w) : radius (gap (K₀ z).val (K₀ w).val) hd b r ≤ C*radius (gap z.val w.val) hd b r :=
    le_of_tendsto' ((hgap.tendsto ((K₀ z).val,(K₀ w).val)).comp ((hKv z).prodMk_nhds (hKv w)))
      fun i => hL i z w
  have hKc : Continuous K₀ := by
    rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_subtype_rng.mpr
    apply weak_of_radius hd hb.le hr
    have h₁ : Tendsto (fun w : M.Domain => radius (gap w.val z.val) hd b r) (𝓝 z) (𝓝 0) :=
      radius_weak hd hb.le hr continuous_subtype_val.continuousAt.tendsto
    have h₂ := h₁.const_mul C
    rw [mul_zero] at h₂
    exact squeeze_zero (fun _ => radius_nonneg _ hd hb.le hr.le) (fun w => hL₀ w z) h₂
  have hI (i) : τ i ∈ Set.Icc (0:ℝ) T := ⟨(hτ i).le,hT i⟩
  have hbd (z : M.Domain) : ∃ v, Tendsto (fun i => V i z-V i x₀) U (𝓝 v) := by
    obtain ⟨B,hB,h⟩ := potential_near (M := M) (D := D) (T := T) hd hb.le hr one_pos
    refine real_limit U (C := 1+B*(2*b)^2) fun i => (h (W i) (hW i) (τ i) (hI i) z x₀).trans ?_
    have h₁ := radius_nonneg (gap z.val x₀.val) hd hb.le hr.le
    have h₂ := gap_cap hd hb.le hr.le z.val x₀.val
    gcongr
  choose V₀ hV₀ using hbd
  have hVd (z w : M.Domain) : Tendsto (fun i => V i w-V i z) U (𝓝 (V₀ w-V₀ z)) := by
    refine ((hV₀ w).sub (hV₀ z)).congr fun i => ?_
    ring
  have hR : Rule M t K₀ V₀ := rule_limit hd hb.le hr hC hL hKc
    (fun i => finite_rule M (W i) (hτ i).le) ht hK hVd
  have hx₀ : K₀ x₀ = x₀ := tendsto_nhds_unique (hK x₀) (fixed_limit hd hb.le hr hw' hτ hT hx ex)
  have hy₀ : K₀ y₀ = y₀ := tendsto_nhds_unique (hK y₀) (fixed_limit hd hb.le hr hw' hτ hT hy ey)
  have hB : Bridge M t b K₀ := Bridge.limit M
    (fun i => finite_bridge M (W i) (hτ i).le fun i j => (hw' i j).2) ht hKv
  have hnear {z : ι → M.Domain} {z₀ : M.Domain} (hz : Tendsto z U (𝓝 z₀)) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in (U : Filter ι), |V i (z i)-V i z₀| ≤ 2*ε := by
    obtain ⟨B,hB,h⟩ := potential_near (M := M) (D := D) (T := T) hd hb.le hr hε
    have h₁ := radius_weak hd hb.le hr (continuous_subtype_val.continuousAt.tendsto.comp hz)
    have h₂ := (h₁.pow 2).const_mul B
    rw [zero_pow (by norm_num),mul_zero] at h₂
    filter_upwards [h₂.eventually_lt_const hε] with i hi
    have h₃ := h (W i) (hW i) (τ i) (hI i) (z i) z₀
    change |V i (z i)-V i z₀| ≤ _ at h₃
    change B*radius (gap (z i).val z₀.val) hd b r ^ 2 < ε at hi
    linarith
  have hle : V₀ y₀ ≤ V₀ x₀ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε' : 0 < ε/5 := by positivity
    rw [← sub_le_iff_le_add']
    apply le_of_tendsto (hVd x₀ y₀)
    filter_upwards [hnear hx hε',hnear hy hε',hV (ε/5) hε'] with i h₁ h₂ h₃
    change V i (y i) ≤ V i (x i)+ε/5 at h₃
    rw [abs_le] at h₁ h₂
    linarith
  have hge : V₀ x₀ ≤ V₀ y₀ := by
    have h := Rule.price_mono M hR ht₀.le hw' ho
    unfold siteValue at h
    rw [hH] at h
    linarith
  obtain ⟨z,hz,hz'⟩ := limit_interior hd hb.le hr hw' hτ hT hD hW hx ex
  exact ordered_equal_value M hd hw hR ht₀ ho hx₀ hy₀ hB ⟨z,carrier_left M ho hx₀ hz,hz'⟩ hH
    (le_antisymm hge hle) (hs.imp (fun h => h.stable M hd hw' ht₀.le) fun h => h.stable M hd hw' ht₀.le)

end unique
end Rate
end Visibility

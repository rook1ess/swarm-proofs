module
public import Visibility.RateChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
No sequence of networks has a hidden mean square that dominates every error of
the recursion, below the density at which the second minors stay bounded.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {d b ρ K T : ℝ} {a : Law L}

namespace Chain
variable {s : ℝ} {c : Chain.{u,v} π s}

/-- The decay factor becomes as small as desired. -/
theorem small_power (hs : 0 < s) (hsT : s < T) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ k : ℕ, s^(k+1)*(B/T^k) ≤ ε := by
  have hT : 0 < T := hs.trans hsT
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(s*B+1) by positivity)
    ((div_lt_one hT).mpr hsT)
  refine ⟨k,?_⟩
  have h₁ : s^(k+1)*(B/T^k) = s*B*(s/T)^k := by
    rw [div_pow,pow_succ]
    ring
  rw [h₁]
  calc
    _ ≤ s*B*(ε/(s*B+1)) := mul_le_mul_of_nonneg_left hk.le (by positivity)
    _ ≤ (s*B+1)*(ε/(s*B+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

/-- Products of two linear functionals of the hidden part are negligible. -/
theorem Tight.linear (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a) (hK : 0 ≤ K)
    {ψ χ : L → C(Msg L,ℝ)} (hψ : ∀ e, Soft K (ψ e)) (hχ : ∀ e, Soft K (χ e)) :
    Negl (c.A M) (c.prod M χ ψ) := by
  obtain ⟨E,hE,hdec⟩ := lin_decay he hM ha (hs.trans hsT) hB
  apply Negl.close
  intro ε hε
  obtain ⟨k,hk⟩ := small_power hs hsT (B := K*(E*K)) (by positivity) hε
  obtain ⟨κ,hκ⟩ := hdec k K ψ hK hψ
  let D := E*K/T^k
  have hT : 0 < T := hs.trans hsT
  have hD : 0 ≤ D := by unfold D;positivity
  let R := fun i => ∑ e, |κ e| * c.mean M i fun P =>
    inner M π (emp P)*|∫ u, hide M π u.val e ∂(emp P).toMeasure|
  have hR : Negl (c.A M) R := Negl.sum h.nonneg Finset.univ fun e _ => (h.constant e).scale _
  have h₁ := h.lin_iterate he hM hs hK hψ hχ (k+1)
  have hR₀ (i : ℕ) : 0 ≤ R i := Finset.sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (by
    have hh := c.mean_mono M i (F := fun _ => 0) fun P =>
      mul_nonneg (inner_nonneg M π (emp P)) (abs_nonneg (∫ u, hide M π u.val e ∂(emp P).toMeasure))
    rwa [c.mean_const] at hh)
  have h₂ (i : ℕ) : |c.prod M χ ((next M π a)^[k+1] ψ) i| ≤ K*D*c.A M i+K*R i := by
    have h₃ := c.mean_abs M i (F := fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
        ∫ u, lin M π ((next M π a)^[k+1] ψ) u ∂(emp P).toMeasure)
      (H := fun P => K*D*inner₂ M π (emp P)+K*∑ e, |κ e| * (inner M π (emp P)*
        |∫ u, hide M π u.val e ∂(emp P).toMeasure|)) fun P => by
      let μ := emp P
      have hm := inner_nonneg M π μ
      have hc (e : L) : Continuous fun u : Msg L => hide M π u.val e*κ e :=
        (hide_cont e).mul continuous_const
      have hc' : Continuous fun u : Msg L => ∑ e, hide M π u.val e*κ e :=
        continuous_finsetSum _ fun e _ => hc e
      have h₄ := rough_integral (M := M) (π := π) μ
        (f := fun u => lin M π ((next M π a)^[k+1] ψ) u-∑ e, hide M π u.val e*κ e)
        ((lin M π _).continuous.sub hc') (r := D) (s := 0) (fun u => by simpa using hκ u)
      rw [integral_sub (compact_int (lin M π _).continuous) (compact_int hc'),
        integral_finsetSum _ fun e _ => compact_int (hc e),zero_mul,add_zero] at h₄
      have h₅ : |∑ e, ∫ u, hide M π u.val e*κ e ∂μ.toMeasure| ≤
          ∑ e, |κ e| * |∫ u, hide M π u.val e ∂μ.toMeasure| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro e _
        rw [integral_mul_const,abs_mul,mul_comm]
      have h₆ : |∫ u, lin M π ((next M π a)^[k+1] ψ) u ∂μ.toMeasure| ≤
          D*inner M π μ+∑ e, |κ e| * |∫ u, hide M π u.val e ∂μ.toMeasure| := by
        have := abs_sub_abs_le_abs_sub (∫ u, lin M π ((next M π a)^[k+1] ψ) u ∂μ.toMeasure)
          (∑ e, ∫ u, hide M π u.val e*κ e ∂μ.toMeasure)
        linarith
      have hS : 0 ≤ ∑ e, |κ e| * |∫ u, hide M π u.val e ∂μ.toMeasure| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_mul]
      refine (mul_le_mul (lin_integral hK hχ μ) h₆ (abs_nonneg _) (by positivity)).trans ?_
      have h₇ := mul_le_mul_of_nonneg_left (inner_sq M π μ) (by positivity : 0 ≤ K*D)
      have h₈ : ∑ e, |κ e| * (inner M π μ*|∫ u, hide M π u.val e ∂μ.toMeasure|) =
          inner M π μ*∑ e, |κ e| * |∫ u, hide M π u.val e ∂μ.toMeasure| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h₈]
      linarith
    rw [c.mean_add,c.mean_mul,c.mean_mul,c.mean_sum] at h₃
    simp only [c.mean_mul] at h₃
    exact h₃
  refine ⟨fun i => |c.prod M χ ψ i-c.t i^(k+1)*c.prod M χ ((next M π a)^[k+1] ψ) i|+
    s^(k+1)*K*R i,?_,Eventually.of_forall fun i => ?_⟩
  · have h₃ : Negl (c.A M) fun i =>
        |c.prod M χ ψ i-c.t i^(k+1)*c.prod M χ ((next M π a)^[k+1] ψ) i| :=
      h₁.bound zero_le_one (Eventually.of_forall fun i => by rw [abs_abs,one_mul])
    exact h₃.add (hR.scale _)
  · have hp : |c.t i^(k+1)*c.prod M χ ((next M π a)^[k+1] ψ) i| ≤
        s^(k+1)*(K*D*c.A M i+K*R i) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg (c.range i).1.le _)]
      exact mul_le_mul (pow_le_pow_left₀ (c.range i).1.le (c.range i).2 _) (h₂ i) (abs_nonneg _)
        (by positivity)
    have h₃ := abs_sub_abs_le_abs_sub (c.prod M χ ψ i)
      (c.t i^(k+1)*c.prod M χ ((next M π a)^[k+1] ψ) i)
    have h₄ : s^(k+1)*(K*D) ≤ ε := by
      have : K*D = K*(E*K)/T^k := by unfold D;ring
      rw [this]
      exact hk
    have h₅ := mul_le_mul_of_nonneg_right h₄ (h.nonneg i)
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (hR₀ i)))]
    linarith

/-! ### Quadratic functionals -/

variable (c) (M) in
def sq (φ : L → L → C(Msg L,ℝ)) (i : ℕ) : ℝ := c.mean M i fun P =>
  ∫ u, quad M π φ u ∂(emp P).toMeasure

/-- The mean of a quadratic function with both vertices drawn from the network. -/
def sqMean (c : Chain.{u,v} π s) (M : SBM L) (φ : L → L → C(Msg L,ℝ)) (i : ℕ) : ℝ :=
  c.mean M i fun P => ∫ u, quadMean M π φ (emp P) u ∂(emp P).toMeasure

theorem Tight.squares (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a)
    (S : Finset (L → C(Msg L,ℝ))) (hS : ∀ χ ∈ S, ∀ e, Soft 1 (χ e)) :
    Negl (c.A M) fun i => ∑ χ ∈ S, c.mean M i fun P =>
      (∫ u, lin M π χ u ∂(emp P).toMeasure)^2 := by
  refine Negl.sum h.nonneg S fun χ hχ => ?_
  have h₂ := h.linear he hM ha hs hsT hB zero_le_one (hS χ hχ) (hS χ hχ)
  have h₃ : c.prod M χ χ = fun i => c.mean M i fun P =>
      (∫ u, lin M π χ u ∂(emp P).toMeasure)^2 := by
    funext i
    unfold prod
    congr 1
    funext P
    exact (pow_two _).symm
  rwa [h₃] at h₂

theorem Tight.quad_first (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (hφ : ∀ e f, Soft K (φ e f)) :
    Negl (c.A M) fun i => c.sq M φ i-c.t i*c.sqMean M φ i := by
  apply Negl.close
  intro ε hε
  obtain ⟨S,B,hS,hB₀,hn⟩ := quad_recur.{u,v} he hM hs hK hε
  refine ⟨fun i => B*(1/(c.N i:ℝ)+(c.V i).meanDependence M (c.t i) (c.N i+1)+c.δ i+
    (c.mean M i fun P => inner₂ M π (emp P)^2)+∑ χ ∈ S, c.mean M i fun P =>
      (∫ u, lin M π χ u ∂(emp P).toMeasure)^2),
    ((((h.size.add h.dep).add h.layer).add h.second).add
      (h.squares he hM ha hs hsT hB S hS)).scale B,?_⟩
  filter_upwards [c.large.eventually hn] with i hi
  have : NeZero (c.N i) := ⟨(c.pos i).ne'⟩
  exact (hi (c.t i) (c.range i) (c.W i) (c.δ i) (c.thin i) φ (c.coarse i) hφ).trans
    (add_le_add le_rfl (le_abs_self _))

theorem Tight.quad_second (h : c.Tight M a) (hM : Margins M d b ρ) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (hφ : ∀ e f, Soft K (φ e f)) :
    Negl (c.A M) fun i => c.sqMean M φ i-c.sq M (next₂ M π a φ) i := by
  apply Negl.close
  intro ε hε
  obtain ⟨G,hG⟩ := quad_swap (π := π) hM hK a hφ hε
  refine ⟨fun i => c.mean M i fun P => inner₂ M π (emp P)*lawGap M π a G (emp P),h.gap G,
    Eventually.of_forall fun i => ?_⟩
  have h₃ := c.mean_close M i
    (F := fun P => ∫ u, quadMean M π φ (emp P) u ∂(emp P).toMeasure)
    (G := fun P => ∫ u, quad M π (next₂ M π a φ) u ∂(emp P).toMeasure)
    (H := fun P => ε*inner₂ M π (emp P)+inner₂ M π (emp P)*lawGap M π a G (emp P)) fun P =>
      (hG (emp P)).trans_eq (by ring)
  rw [c.mean_add,c.mean_mul] at h₃
  exact h₃.trans (add_le_add le_rfl (le_abs_self _))

theorem Tight.quad_step (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (hφ : ∀ e f, Soft K (φ e f)) :
    Negl (c.A M) fun i => c.sq M φ i-c.t i*c.sq M (next₂ M π a φ) i := by
  have h₁ := h.quad_first he hM ha hs hsT hB hK hφ
  have h₂ := h.quad_second hM hK hφ
  have h₃ := h₁.add (h₂.times (u := c.t) (B := s) fun i => by
    rw [abs_of_pos (c.range i).1]
    exact (c.range i).2)
  have he' : (fun i => c.sq M φ i-c.t i*c.sq M (next₂ M π a φ) i) = fun i =>
      c.sq M φ i-c.t i*c.sqMean M φ i+c.t i*(c.sqMean M φ i-c.sq M (next₂ M π a φ) i) := by
    funext i
    ring
  rw [he']
  exact h₃

omit [DecidableEq L] [Nonempty L] in
theorem soft_iterate₂ (hM : Margins M d b ρ) (a : Law L) (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)}
    (hφ : ∀ e f, Soft K (φ e f)) (m : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ e f, Soft K' ((next₂ M π a)^[m] φ e f) := by
  have hb : 0 < b := hM.low.trans_le hM.order
  have hd := hM.low
  induction m with
  | zero => exact ⟨K,hK,hφ⟩
  | succ m ih =>
    obtain ⟨K',hK',h⟩ := ih
    refine ⟨stepCost d b*K',mul_nonneg (by unfold stepCost;positivity) hK',fun e f => ?_⟩
    rw [Function.iterate_succ_apply']
    exact next₂_soft (π := π) hM.low hM.kernel hK' a h e f

theorem Tight.quad_iterate (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (hφ : ∀ e f, Soft K (φ e f)) (m : ℕ) :
    Negl (c.A M) fun i => c.sq M φ i-c.t i^m*c.sq M ((next₂ M π a)^[m] φ) i := by
  induction m with
  | zero => simpa using Negl.zero h.nonneg
  | succ m ih =>
    obtain ⟨K',hK',hm⟩ := soft_iterate₂ (π := π) hM a hK hφ m
    have h₁ := h.quad_step he hM ha hs hsT hB hK' hm
    have h₂ := ih.add (h₁.times (u := fun i => c.t i^m) (B := s^m) fun i => by
      rw [abs_of_nonneg (pow_nonneg (c.range i).1.le m)]
      exact pow_le_pow_left₀ (c.range i).1.le (c.range i).2 m)
    have he' : (fun i => c.sq M φ i-c.t i^(m+1)*c.sq M ((next₂ M π a)^[m+1] φ) i) =
        fun i => c.sq M φ i-c.t i^m*c.sq M ((next₂ M π a)^[m] φ) i+
          c.t i^m*(c.sq M ((next₂ M π a)^[m] φ) i-
            c.t i*c.sq M (next₂ M π a ((next₂ M π a)^[m] φ)) i) := by
      funext i
      rw [Function.iterate_succ_apply',pow_succ]
      ring
    rw [he']
    exact h₂

/-- The sum of the squares of the hidden coordinates. -/
def unitForm (e f : L) : C(Msg L,ℝ) := ContinuousMap.const _ (if e = f then 1 else 0)

omit [Nonempty L] in
theorem unit_soft (e f : L) : Soft 1 (unitForm e f) := by
  constructor
  · intro u
    change |if e = f then (1:ℝ) else 0| ≤ 1
    split <;> simp
  · intro u v
    change |(if e = f then (1:ℝ) else 0)-if e = f then (1:ℝ) else 0| ≤ _
    rw [sub_self,abs_zero,one_mul]
    exact dist_nonneg' u v

omit [Nonempty L] in
theorem unit_lower (u : Msg L) :
    rough M π u^2 ≤ Fintype.card L*quad M π (fun e f : L => unitForm e f) u := by
  have h₁ : quad M π (fun e f : L => unitForm e f) u = ∑ e, hide M π u.val e^2 := by
    change ∑ e, ∑ f, hide M π u.val e*hide M π u.val f*(if e = f then 1 else 0) = _
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact (pow_two _).symm
  rw [h₁,← hide_rough]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
    (f := fun e => |hide M π u.val e|)
  simpa only [sq_abs,Finset.card_univ] using h

/-- The sequence cannot exist. -/
theorem Tight.false (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (ha : Classy M π a) (hs : 0 < s) (hsT : s < T) (hB : Walk.Bounded M T a) : False := by
  apply Negl.false h.positive
  let φ : L → L → C(Msg L,ℝ) := fun e f => unitForm e f
  have hT : 0 < T := hs.trans hsT
  obtain ⟨E,hE,hdec⟩ := quad_decay he hM ha hT hB
  let q : ℝ := Fintype.card L
  have hq : 0 ≤ q := Nat.cast_nonneg _
  apply Negl.close
  intro ε hε
  obtain ⟨k,hk⟩ := small_power hs hsT (B := q*E) (by positivity) hε
  have h₁ := h.quad_iterate he hM ha hs hsT hB zero_le_one (φ := φ) unit_soft (k+1)
  let D := E/T^k
  have h₂ (i : ℕ) : |c.sq M ((next₂ M π a)^[k+1] φ) i| ≤ D*c.A M i := by
    have h₃ := c.mean_abs M i (F := fun P => ∫ u, quad M π ((next₂ M π a)^[k+1] φ) u
        ∂(emp P).toMeasure) (H := fun P => D*inner₂ M π (emp P)) fun P => by
      have h₄ := rough_integral (M := M) (π := π) (emp P)
        (quad M π ((next₂ M π a)^[k+1] φ)).continuous (r := 0) (s := D) (fun u => by
          have h₅ := hdec k 1 φ zero_le_one unit_soft u
          rw [mul_one] at h₅
          rw [zero_mul,zero_add]
          exact h₅)
      rwa [zero_mul,zero_add] at h₄
    rw [c.mean_mul] at h₃
    exact h₃
  refine ⟨fun i => q*|c.sq M φ i-c.t i^(k+1)*c.sq M ((next₂ M π a)^[k+1] φ) i|,?_,
    Eventually.of_forall fun i => ?_⟩
  · exact (h₁.bound zero_le_one (Eventually.of_forall fun i => by
      rw [abs_abs,one_mul]) : Negl (c.A M) fun i =>
        |c.sq M φ i-c.t i^(k+1)*c.sq M ((next₂ M π a)^[k+1] φ) i|).scale q
  · have h₃ : c.A M i ≤ q*c.sq M φ i := by
      have h₄ := c.mean_mono M i (F := fun P => inner₂ M π (emp P))
        (G := fun P => q*∫ u, quad M π φ u ∂(emp P).toMeasure) fun P => by
        rw [← integral_const_mul]
        exact integral_mono (compact_int ((rough_cont M π).pow 2))
          (compact_int (continuous_const.mul (quad M π φ).continuous)) unit_lower
      rw [c.mean_mul] at h₄
      exact h₄
    have hp : |c.t i^(k+1)*c.sq M ((next₂ M π a)^[k+1] φ) i| ≤ s^(k+1)*(D*c.A M i) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg (c.range i).1.le _)]
      exact mul_le_mul (pow_le_pow_left₀ (c.range i).1.le (c.range i).2 _) (h₂ i) (abs_nonneg _)
        (by positivity)
    have h₄ := (le_abs_self (c.sq M φ i)).trans (show |c.sq M φ i| ≤ _ from by
      have := abs_sub_abs_le_abs_sub (c.sq M φ i)
        (c.t i^(k+1)*c.sq M ((next₂ M π a)^[k+1] φ) i)
      linarith [this] :
        |c.sq M φ i| ≤ |c.sq M φ i-c.t i^(k+1)*c.sq M ((next₂ M π a)^[k+1] φ) i|+
          s^(k+1)*(D*c.A M i))
    have h₅ : s^(k+1)*(q*D) ≤ ε := by
      have : q*D = q*E/T^k := by unfold D;ring
      rw [this]
      exact hk
    have h₆ := mul_le_mul_of_nonneg_right h₅ (h.nonneg i)
    have h₇ := mul_le_mul_of_nonneg_left h₄ hq
    rw [abs_of_nonneg (h.nonneg i),abs_of_nonneg (mul_nonneg hq (abs_nonneg _))]
    linarith

end Chain
end Inside
end Visibility

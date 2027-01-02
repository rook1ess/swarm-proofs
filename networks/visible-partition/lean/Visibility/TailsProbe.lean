module
public import Visibility.TailsPeak
public import Visibility.ProbeIdentity
public import Visibility.RateMark

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Finitely many binary channels control a continuous functional of a law of
messages. Thin channels hardly change the laws of maximal potential. -/

set_option linter.unusedSectionVars false

namespace Tails
open MeasureTheory Real ReplicaMetric Visibility.Star Pin Side
variable {L : Type*} [Fintype L] {μ ν : Law L} {d b : ℝ}

section separation
variable [DecidableEq L]

theorem readout_separates (hd : 0 < d) (hb : d < b) (hp : ∀ a, gap μ ν (position a) = 0)
    (hr : ∀ g, ReplicaMetric.Box d b g → readout μ g = readout ν g) : μ = ν := by
  have zero {F : Dual L → ℝ} (hf : Covered hd b 1 F) : F (gap μ ν) = 0 := by
    let E := gap μ ν
    let R := radius E hd b 1
    have hR' : 0 ≤ R := radius_nonneg E hd hb.le le_rfl
    by_contra hz
    have hp' : 0 < |F E| := abs_pos.mpr hz
    let ε := |F E|/(R+1)
    have hε : 0 < ε := div_pos hp' (by positivity)
    obtain ⟨A,C,hA,_,ha⟩ := hf ε hε
    have hsig : ReplicaMetric.signal hd A E = 0 := by
      have hq (g) (h : g ∈ A) : |E (entropyTest hd g)| = 0 := by
        have h₁ : E (entropyTest hd g) = readout μ g-readout ν g := by
          change action μ _-action ν _ = _
          rw [readout_apply hd (hA g h),readout_apply hd (hA g h)]
        rw [h₁,hr g (hA g h),sub_self,abs_zero]
      have hc (a : L) : E (position a) = 0 := hp a
      simp only [ReplicaMetric.signal,hc,abs_zero,Finset.sum_const_zero,zero_add]
      exact Finset.sum_eq_zero hq
    have hle : |F E| ≤ ε*R := by simpa only [hsig,mul_zero,add_zero] using ha E
    have he : ε*(R+1) = |F E| := div_mul_cancel₀ _ (by positivity)
    linarith only [hle,he,hε]
  have he : gap μ ν = 0 := by
    apply vanishing
    intro k x
    have hg : ReplicaMetric.Box d b (fun _ : L => d) := fun _ => ⟨le_rfl,hb.le⟩
    have hz := zero (cover_atom hd hb le_rfl hg x)
    rw [scalar_atom hd hb.le,map_smul,smul_eq_mul] at hz
    rw [mul_one]
    exact (mul_eq_zero.mp hz).resolve_left hd.ne'
  apply Star.ext_law
  intro f
  apply sub_eq_zero.mp
  change gap μ ν f = 0
  rw [he]
  rfl

/-- A binary channel that sees one label, with a baseline to be chosen. -/
def peek (a : L) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) : Side L Bool where
  kernel i := coin ((1+if i = a then 1 else 0)/3)
  base := coin q
  positive i y := Side.coin_positive (by split <;> constructor <;> norm_num) y
  full y := Side.coin_positive hq y

/-- The weights do not see the baseline. Stated for one baseline at a time, so that
two different baselines are never compared by reduction. -/
theorem peek_weight (a : L) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (y : Bool) (u : Msg L) :
    (peek a hq).weight y u =
      linearTest (fun i => (coin ((1+if i = a then 1 else 0)/3)).weight y) u := rfl

theorem peek_gap (a : L) (u : Msg L) :
    (peek a (q := 1/3) ⟨by norm_num,by norm_num⟩).cost u-
      (peek a (q := 1/2) ⟨by norm_num,by norm_num⟩).cost u =
      (log (3/4)+log 2/3)+log 2/3*u.val a := by
  let W := peek a (q := 1/3) ⟨by norm_num,by norm_num⟩
  let V := peek a (q := 1/2) ⟨by norm_num,by norm_num⟩
  have hw (y : Bool) : W.weight y u = V.weight y u :=
    (peek_weight a _ y u).trans (peek_weight a _ y u).symm
  have h₁ : W.weight true u = 1/3+u.val a/3 := by
    have h (i : L) : ((W.kernel i).weight true)*u.val i =
        1/3*u.val i+1/3*((if i = a then 1 else 0)*u.val i) := by
      change clip ((1+if i = a then 1 else 0)/3)*u.val i = _
      rw [clip_eq (by split <;> norm_num) (by split <;> norm_num)]
      ring
    unfold Side.weight linearTest
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,u.property.2]
    simp
    ring
  have h₂ : W.weight false u = 1-W.weight true u := by
    have := W.total u
    rw [Fintype.sum_bool] at this
    linarith
  have b₁ : W.base.weight true = 1/3 := by
    change clip (1/3) = 1/3
    exact clip_eq (by norm_num) (by norm_num)
  have b₂ : W.base.weight false = 2/3 := by
    change 1-clip (1/3) = 2/3
    rw [clip_eq (by norm_num) (by norm_num)]
    norm_num
  have b₃ : V.base.weight true = 1/2 := by
    change clip (1/2) = 1/2
    exact clip_eq (by norm_num) (by norm_num)
  have b₄ : V.base.weight false = 1/2 := by
    change 1-clip (1/2) = 1/2
    rw [clip_eq (by norm_num) (by norm_num)]
    norm_num
  change W.cost u-V.cost u = _
  rw [W.cost_formula,V.cost_formula,Fintype.sum_bool,Fintype.sum_bool]
  unfold Side.ratio
  rw [← hw,← hw,b₁,b₂,b₃,b₄]
  have p₁ := (W.weight_pos true u).ne'
  have p₂ := (W.weight_pos false u).ne'
  rw [log_div p₁ (by norm_num),log_div p₂ (by norm_num),log_div p₁ (by norm_num),
    log_div p₂ (by norm_num)]
  have l₁ : log (1/2:ℝ)-log (1/3) = log (3/4)+log 2 := by
    rw [← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  have l₂ : log (1/2:ℝ)-log (2/3) = log (3/4) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have e : W.weight true u*(log (W.weight true u)-log (1/3))+
      W.weight false u*(log (W.weight false u)-log (2/3))-
      (W.weight true u*(log (W.weight true u)-log (1/2))+
      W.weight false u*(log (W.weight false u)-log (1/2))) =
      W.weight true u*(log (1/2)-log (1/3))+W.weight false u*(log (1/2)-log (2/3)) := by ring
  rw [e,l₁,l₂,h₂,h₁]
  ring

/-- The averages of all binary channels determine a law. -/
theorem binary_separates (h : ∀ H : Side L Bool, H.average μ = H.average ν) : μ = ν := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  apply readout_separates (d := 1/2) (b := 2) (by norm_num) (by norm_num)
  · intro a
    have hm (ξ : Law L) : (peek a (q := 1/3) ⟨by norm_num,by norm_num⟩).average ξ-
        (peek a (q := 1/2) ⟨by norm_num,by norm_num⟩).average ξ =
        (log (3/4)+log 2/3)+log 2/3*∫ u, u.val a ∂ξ.toMeasure := by
      unfold Side.average
      rw [← integral_sub (compact_int (Side.cost_cont _)) (compact_int (Side.cost_cont _))]
      simp only [peek_gap]
      rw [integral_add (integrable_const _) ((compact_int (coord_cont a)).const_mul _),
        integral_const,probReal_univ,one_smul,integral_const_mul]
    have h₁ := hm μ
    have h₂ := hm ν
    rw [h,h] at h₁
    rw [gap_eval]
    change ∫ u, u.val a ∂μ.toMeasure-∫ u, u.val a ∂ν.toMeasure = 0
    have h₃ : log 2/3*(∫ u, u.val a ∂μ.toMeasure-∫ u, u.val a ∂ν.toMeasure) = 0 := by linarith
    exact (mul_eq_zero.mp h₃).resolve_left (by positivity)
  · intro g hg
    have hs (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/6) : |readout μ g-readout ν g| ≤ 34*s := by
      have ha : Admissible (1/2) 2 s g :=
        Rate.mark_admissible (by norm_num) hg hs (by linarith) (by linarith)
      have h₁ := Rate.mark_average ha (by norm_num) μ
      have h₂ := Rate.mark_average ha (by norm_num) ν
      rw [h] at h₁
      rw [abs_le]
      constructor
      · apply le_of_mul_le_mul_left _ hs
        nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
      · apply le_of_mul_le_mul_left _ hs
        nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
    by_contra hn
    have hp : 0 < |readout μ g-readout ν g| := abs_pos.mpr (sub_ne_zero.mpr hn)
    have := hs (min (1/6) (|readout μ g-readout ν g|/68)) (by positivity) (min_le_left _ _)
    have h₃ : min (1/6) (|readout μ g-readout ν g|/68) ≤ |readout μ g-readout ν g|/68 :=
      min_le_right _ _
    linarith

/-- A continuous functional is controlled by finitely many binary channels. -/
theorem finite_probes (f : C(Msg L,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (Side L Bool)) (C : ℝ), 0 < C ∧ ∀ μ ν : Law L,
      |eval f μ-eval f ν| ≤ ε+C*∑ H ∈ J, |H.average μ-H.average ν| := by
  have hc (H : Side L Bool) : Continuous fun z : Law L × Law L =>
      |H.average z.1-H.average z.2| :=
    (((eval_cont (costTest H)).comp continuous_fst).sub
      ((eval_cont (costTest H)).comp continuous_snd)).abs
  obtain ⟨J,C,hC,h⟩ := compact_tests (X := Law L × Law L)
    (f := fun z => |eval f z.1-eval f z.2|)
    (g := fun (H : Side L Bool) z => |H.average z.1-H.average z.2|)
    (((eval_cont f).comp continuous_fst).sub ((eval_cont f).comp continuous_snd)).abs hc
    (fun _ _ => abs_nonneg _) (fun z hz => by
      have : z.1 = z.2 := binary_separates fun H => sub_eq_zero.mp (abs_eq_zero.mp (hz H))
      rw [this]
      simp) hε
  exact ⟨J,C,hC,fun μ ν => h (μ,ν)⟩

end separation

section thin
variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- A channel that says little and hardly changes the messages. -/
def Thin (E : Side L Z) (s : ℝ) : Prop :=
  (∀ u, E.cost u ≤ s) ∧ ∀ (g : C(Msg L,ℝ)) u, |E.test g u-g u| ≤ s*‖g‖

theorem Thin.append {E : Side L Z} {F : Side L Y} {s r : ℝ} (h : Thin E s) (h' : Thin F r) :
    Thin (E.append F) (s+r) := by
  constructor
  · intro u
    rw [append_cost]
    exact add_le_add (h.1 u) ((E.test_mono h'.1 u).trans_eq (E.test_const r u))
  · intro g u
    rw [append_test]
    have h₁ := E.test_abs (h'.2 g) u
    rw [E.test_sub] at h₁
    have h₂ := abs_add_le (E.test (F.test g) u-E.test g u) (E.test g u-g u)
    rw [sub_add_sub_cancel] at h₂
    linarith [h.2 g u]

theorem Thin.mono {E : Side L Z} {s r : ℝ} (h : Thin E s) (hr : s ≤ r) : Thin E r :=
  ⟨fun u => (h.1 u).trans hr,fun g u => (h.2 g u).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))⟩

theorem empty_thin : Thin (empty L) 0 := by
  constructor
  · intro u
    rw [cost_formula]
    simp only [Side.ratio,empty_weight]
    simp [empty,uniform]
  · intro g u
    simp [test,empty_weight,empty_post]

theorem gate_cost (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (u : Msg L) :
    (MarkFlow.gate H hp).cost u = p*H.cost u := by
  rw [← Side.coord_info,← Side.coord_info,MarkFlow.gate_info]

theorem gate_average (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (μ : Law L) :
    (MarkFlow.gate H hp).average μ = p*H.average μ := by
  unfold Side.average
  rw [← integral_const_mul]
  simp only [gate_cost]

theorem gate_weight (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (u : Msg L) (z : Z) :
    (MarkFlow.gate H hp).weight (.inl z) u = p*H.weight z u := by
  unfold Side.weight linearTest
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

theorem gate_rest (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (u : Msg L) :
    (MarkFlow.gate H hp).weight (.inr ()) u = 1-p := by
  change ∑ a, (1-p)*u.val a = _
  rw [← Finset.mul_sum,u.property.2,mul_one]

theorem gate_test (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (f : Msg L → ℝ)
    (u : Msg L) : (MarkFlow.gate H hp).test f u = p*H.test f u+(1-p)*f u := by
  have h₁ (z : Z) : (MarkFlow.gate H hp).posterior (.inl z) u = H.posterior z u := by
    apply Subtype.ext
    funext a
    apply mul_left_cancel₀ ((MarkFlow.gate H hp).weight_pos (.inl z) u).ne'
    rw [Side.bayes,gate_weight,mul_assoc,Side.bayes]
    exact mul_assoc _ _ _
  have h₂ : (MarkFlow.gate H hp).posterior (.inr ()) u = u := by
    apply Subtype.ext
    funext a
    apply mul_left_cancel₀ ((MarkFlow.gate H hp).weight_pos (.inr ()) u).ne'
    rw [Side.bayes,gate_rest]
    rfl
  rw [Side.test,Fintype.sum_sum_type]
  simp only [gate_weight,h₁,Finset.univ_unique,Finset.sum_singleton]
  change _+(MarkFlow.gate H hp).weight (.inr ()) u*f ((MarkFlow.gate H hp).posterior (.inr ()) u) = _
  rw [gate_rest,h₂,Side.test,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _

/-- The size of a probe. -/
def girth (H : Side L Z) : ℝ := ‖costTest H‖+2

theorem girth_pos (H : Side L Z) : 0 < girth H := by unfold girth; positivity

theorem cost_girth (H : Side L Z) (u : Msg L) : H.cost u ≤ girth H := by
  have h := (le_abs_self _).trans ((costTest H).norm_coe_le_norm u)
  change H.cost u ≤ _ at h
  unfold girth
  linarith

theorem gate_thin (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    Thin (MarkFlow.gate H hp) (p*girth H) := by
  constructor
  · intro u
    rw [gate_cost]
    exact mul_le_mul_of_nonneg_left (cost_girth H u) hp.1.le
  · intro g u
    have h₁ : |H.test g u| ≤ ‖g‖ := H.test_abs (fun v => g.norm_coe_le_norm v) u
    have h₂ : |g u| ≤ ‖g‖ := g.norm_coe_le_norm u
    rw [gate_test,show p*H.test g u+(1-p)*g u-g u = p*(H.test g u-g u) by ring,abs_mul,
      abs_of_pos hp.1,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.1.le
    unfold girth
    have h₃ := abs_sub (H.test g u) (g u)
    nlinarith [norm_nonneg (costTest H),norm_nonneg g,mul_nonneg (norm_nonneg (costTest H)) (norm_nonneg g)]

end thin

section near
variable {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (M : SBM L) {t : ℝ} (ht : 0 ≤ t)

theorem near_best (f : C(Msg L,ℝ)) {c : ℝ} (h : ∀ x, W.Best M ht x → eval f x.val < c) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : M.Domain,
      (∀ g : C(Msg L,ℝ), |eval g x.val-eval g (W.operator M ht x).val| ≤ s*‖g‖) →
      W.peak M ht-s ≤ W.potential M t x.val → eval f x.val < c := by
  by_contra! hn
  choose x hx hp hf using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y := (U.map x).lim
  have hy : Tendsto x (U : Filter ℕ) (𝓝 y) := (U.map x).le_nhds_lim
  have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have he (g : C(Msg L,ℝ)) : Tendsto (fun n => eval g (x n).val) (U : Filter ℕ) (𝓝 (eval g y.val)) :=
    ((eval_cont g).comp continuous_subtype_val).continuousAt.tendsto.comp hy
  have ho (g : C(Msg L,ℝ)) : Tendsto (fun n => eval g (W.operator M ht (x n)).val) (U : Filter ℕ)
      (𝓝 (eval g (W.operator M ht y).val)) :=
    ((eval_cont g).comp (continuous_subtype_val.comp (W.operator_cont M ht))).continuousAt.tendsto.comp hy
  have hs : W.Steady M ht y := by
    apply Subtype.ext
    apply Star.ext_law
    intro g
    have h₁ := ((he g).sub (ho g)).abs
    have h₂ := hz.mul_const ‖g‖
    rw [zero_mul] at h₂
    have h₃ := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => hx n g)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp h₃)).symm
  have hq : W.peak M ht ≤ W.potential M t y.val := by
    have h₁ : Tendsto (fun n => W.potential M t (x n).val) (U : Filter ℕ)
        (𝓝 (W.potential M t y.val)) :=
      ((W.potential_cont M ht).comp continuous_subtype_val).continuousAt.tendsto.comp hy
    have h₂ := (tendsto_const_nhds (x := W.peak M ht)).sub hz
    rw [sub_zero] at h₂
    exact le_of_tendsto_of_tendsto h₂ h₁ (Eventually.of_forall hp)
  exact ((ge_of_tendsto (he f) (Eventually.of_forall hf)).trans_lt
    (h y (best_of_peak hs hq))).false

/-- The largest value over the best laws is attained. -/
theorem best_margin (f : C(Msg L,ℝ)) {c : ℝ} (h : ∀ x, W.Best M ht x → eval f x.val < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, W.Best M ht x → eval f x.val < c-ε := by
  have hk : IsCompact {x | W.Best M ht x} := by
    have he : {x | W.Best M ht x} = {x | W.Steady M ht x} ∩
        {x | W.peak M ht ≤ W.potential M t x.val} := by
      ext x
      exact ⟨fun hx => ⟨hx.1,hx.peak.ge⟩,fun hx => best_of_peak hx.1 hx.2⟩
    rw [he]
    exact (W.compact_steady M ht).inter_right (isClosed_le continuous_const
      ((W.potential_cont M ht).comp continuous_subtype_val))
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn (W.best_exists M ht)
    ((eval_cont f).comp continuous_subtype_val).continuousOn
  have h₁ := h x hx
  refine ⟨(c-eval f x.val)/2,by linarith,fun y hy => ?_⟩
  have h₂ : eval f y.val ≤ eval f x.val := hm hy
  linarith

variable {W M ht}

/-- A best law of a slightly larger channel passes the two tests of `near_best`. -/
theorem thin_best {E : Side L Z} {s : ℝ} (hE : Thin E s) {x : M.Domain}
    (hx : (W.append E).Best M ht x) :
    (∀ g : C(Msg L,ℝ), |eval g x.val-eval g (W.operator M ht x).val| ≤ s*‖g‖) ∧
      W.peak M ht-s ≤ W.potential M t x.val := by
  have h₁ : x.val = E.fuse (W.operator M ht x).val := by
    have h₂ : ((W.append E).operator M ht x).val = E.fuse (W.operator M ht x).val :=
      W.append_fuse E _
    rw [← h₂,show (W.append E).operator M ht x = x from hx.1]
  constructor
  · intro g
    let ξ := (W.operator M ht x).val
    have h₂ : eval g x.val = ∫ u, E.test g u ∂ξ.toMeasure := by
      unfold Star.eval
      rw [h₁]
      exact E.fuse_eval _ g.continuous
    rw [h₂]
    change |∫ u, E.test g u ∂ξ.toMeasure-∫ u, g u ∂ξ.toMeasure| ≤ _
    rw [← integral_sub (compact_int (E.test_cont g.continuous)) (compact_int g.continuous)]
    have := norm_integral_le_of_norm_le_const (μ := ξ.toMeasure)
      (f := fun u => E.test g u-g u) (C := s*‖g‖) (Eventually.of_forall fun u => hE.2 g u)
    rwa [probReal_univ,mul_one] at this
  · have h₂ := W.append_potential E M ht x
    have h₃ := E.average_le hE.1 (W.operator M ht x).val
    have h₄ := W.peak_mono E M ht
    rw [hx.peak] at h₂
    unfold Side.average at h₃
    linarith

end near

end Tails
end Visibility

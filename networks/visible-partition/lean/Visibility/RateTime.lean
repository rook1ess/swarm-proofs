module
public import Visibility.RateStar
public import Visibility.RateGraph
public import Visibility.SideBudget
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The price of a finite graph as a function of the density. At density zero it does
not depend on the size, it is uniformly Lipschitz, and its secants are bounded by
the slope at the right end.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL
universe u v

section products
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem coord_expect (p : I → FiniteLaw X) (f : X → ℝ) (i : I) :
    (FiniteLaw.pi p).expect (fun x => f (x i)) = (p i).expect f := by
  rw [← average_invariant p i]
  unfold FiniteLaw.average
  simp [expect_const]

theorem product_KL (p q : I → FiniteLaw X) (hp : ∀ i x, 0 < (p i).weight x)
    (hq : ∀ i x, 0 < (q i).weight x) :
    Pin.KL (FiniteLaw.pi p) (FiniteLaw.pi q) = ∑ i, Pin.KL (p i) (q i) := by
  have h (y : I → X) : Real.log ((FiniteLaw.pi p).weight y/(FiniteLaw.pi q).weight y) =
      ∑ i, Real.log ((p i).weight (y i)/(q i).weight (y i)) := by
    change Real.log ((∏ i, (p i).weight (y i))/(∏ i, (q i).weight (y i))) = _
    rw [← Finset.prod_div_distrib,Real.log_prod fun i _ => (div_pos (hp i _) (hq i _)).ne']
  unfold Pin.KL
  simp only [h,expect_fintype_sum]
  exact Finset.sum_congr rfl fun i _ => coord_expect p
    (fun x => Real.log ((p i).weight x/(q i).weight x)) i

end products

variable {L : Type u} [Fintype L] [DecidableEq L] {Y : Type v} [Fintype Y]
  {Z : Type*} [Fintype Z] (M : SBM L) (W : Side L Y) (H : Side L Z)
  {n : ℕ} {d b r s t T z : ℝ}

omit [DecidableEq L] in
theorem column_iid_info (n : ℕ) : (W.column n).info (M.iid n) = n*W.cost M.centre := by
  have he : (M.iid n).output (W.column n).kernel =
      FiniteLaw.pi (fun _ : Fin n => M.prior.output W.kernel) :=
    pi_output (fun _ : Fin n => M.prior) (fun _ => W.kernel)
  rw [Side.info,Pin.price,he]
  change Pin.KL (FiniteLaw.pi fun _ : Fin n => M.prior.output W.kernel)
    (FiniteLaw.pi fun _ : Fin n => W.base) = _
  rw [product_KL _ _ (fun _ => W.output_pos M.prior) (fun _ => W.full)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [W.cost_centre]
  rfl

def coinCap (d b : ℝ) := b*width d b+2*(b+1)

theorem coinCap_pos (hd : 0 < d) (hb : 0 < b) : 0 < coinCap d b := by
  have := width_pos hd hb
  unfold coinCap
  positivity

theorem coin_KL {τ x : ℝ} (hd : 0 < d) (sm : Small τ b) (hx : x ∈ Set.Icc d b) :
    Pin.KL (coin (τ*x)) (coin (τ*1)) ≤ τ*coinCap d b := by
  have hp := sm.pos
  have hh := sm.half
  have hx₀ := hd.trans_le hx.1
  have hm := mul_pos hp hx₀
  have hm' : τ*x ≤ 1/2 := sm.bound hx.2
  unfold Pin.KL expect
  rw [Fintype.sum_bool]
  have hc : clip τ = τ := clip_eq hp.le (by linarith)
  simp only [coin,mul_one,clip_eq hm.le (by linarith : τ*x ≤ 1),hc,Bool.false_eq_true,↓reduceIte]
  rw [mul_div_cancel_left₀ _ hp.ne']
  have h₁ : τ*x*Real.log x ≤ τ*(b*width d b) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hl := log_bound hd sm.top (x := x) ⟨by linarith [hx.1],by linarith [hx.2,sm.hpos]⟩
    have hw := (width_pos hd sm.hpos).le
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hx₀.le).trans
      (mul_le_mul_of_nonneg_right hx.2 hw)
  have h₂ : (1-τ*x)*Real.log ((1-τ*x)/(1-τ)) ≤ τ*(2*(b+1)) := by
    have h₃ : 0 < 1-τ := by linarith
    have h₄ : 0 < 1-τ*x := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos h₄ h₃)
    have he : (1-τ*x)/(1-τ)-1 = τ*(1-x)/(1-τ) := by field_simp;ring
    rw [he] at hl
    have h₅ : τ*(1-x)/(1-τ) ≤ τ*(2*(b+1)) := by
      rw [div_le_iff₀ h₃,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      have hb := sm.hpos
      nlinarith
    have h₆ : 0 ≤ τ*(2*(b+1)) := by have := sm.hpos;positivity
    calc
      _ ≤ (1-τ*x)*(τ*(2*(b+1))) := mul_le_mul_of_nonneg_left (hl.trans h₅) h₄.le
      _ ≤ _ := mul_le_of_le_one_left h₆ (by linarith)
  unfold coinCap
  linarith only [h₁,h₂,mul_add τ (b*width d b) (2*(b+1))]

theorem edge_square (n : ℕ) : (Fintype.card (Edge n):ℝ) ≤ (n:ℝ)^2 := by
  have h : Fintype.card (Edge n) ≤ n^2 := by
    apply (Fintype.card_subtype_le _).trans_eq
    simp [sq]
  exact_mod_cast h

variable [NeZero n] (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

theorem count_pos (n : ℕ) [NeZero n] : (0:ℝ) < n :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

include hd hw in
omit [DecidableEq L] in
theorem raw_upper (sm : Small (t/n) b) (Q : FiniteLaw (Labels n L)) :
    M.rawD t Q ∈ Set.Icc 0 (n*(t*coinCap d b)) := by
  have hu (a i) := (hw a i).2
  have hn := count_pos n
  rw [← M.network_info sm hu]
  refine ⟨Side.info_pos _ _,((M.network sm hu).upper_true Q).trans ?_⟩
  apply le_trans (expect_mono Q (g := fun _ => (Fintype.card (Edge n):ℝ)*(t/n*coinCap d b)) ?_)
  · rw [expect_const]
    have hc := (coinCap_pos hd sm.hpos).le
    apply (mul_le_mul_of_nonneg_right (edge_square n) (mul_nonneg sm.pos.le hc)).trans_eq
    field_simp
  · intro x
    change Pin.KL (M.channel t x) (reference (Edge n) (t/n)) ≤ _
    rw [M.channel_eq]
    have hv : Valid (M.weights n x) (t/n) := fun i =>
      ⟨mul_pos sm.pos (hd.trans_le (M.edge_box hw x i).1),
        lt_of_le_of_lt (sm.bound (M.edge_box hw x i).2) (by norm_num)⟩
    change Pin.KL (FiniteLaw.pi fun i => coin (t/n*M.weights n x i))
      (FiniteLaw.pi fun _ => coin (t/n*1)) ≤ _
    have hq := null_valid (Edge n) sm.domain
    have hc {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (y : Bool) : 0 < (coin p).weight y := by
      simp only [coin,clip_eq hp.1.le hp.2.le]
      split
      · exact hp.1
      · exact sub_pos.mpr hp.2
    rw [product_KL _ _ (fun i => hc (hv i)) (fun i => hc (hq i))]
    apply (Finset.sum_le_sum fun i _ => coin_KL hd sm (M.edge_box hw x i)).trans_eq
    simp

omit [DecidableEq L] [NeZero n] in
theorem raw_start (Q : FiniteLaw (Labels n L)) : M.rawD 0 Q = 0 := by
  have h : Binary.mass Q (M.weights n) 0 = nullMass (Edge n) 0 := by
    have he (x : Labels n L) : Binary.kernel (M.weights n) 0 x =
        trial (fun _ : Edge n => 1) 0 := by
      unfold Binary.kernel trial
      simp only [zero_mul]
    unfold Binary.mass obsLaw nullMass
    funext g
    change Q.expect (fun x => (Binary.kernel (M.weights n) 0 x).weight g) = _
    simp only [he,expect_const]
  rw [rawD,zero_div,divergence,h,kl]
  unfold perspective
  apply Finset.sum_eq_zero
  intro g _
  by_cases hg : nullMass (Edge n) 0 g = 0
  · simp [hg]
  · simp [div_self hg,Λ]

def timeCap (d b : ℝ) := edgeCost d b+(2*b+1)^2+coinCap d b

theorem timeCap_pos (hd : 0 < d) (hb : 0 < b) : 0 < timeCap d b := by
  have := cost_pos hd hb
  have := coinCap_pos hd hb
  unfold timeCap
  positivity

theorem observed_abs {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (P : FiniteLaw X)
    (W : Side X Y) (V : Side X Z) {a z B : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hB : 0 ≤ B)
    {F : Eval X} (h : ∀ Q, |F Q| ≤ B) : |observed P W V a F z| ≤ B := by
  have hF : Limited F := ⟨B,hB,h⟩
  rw [abs_le]
  constructor
  · have hh := observed_compare (C := 1) (D := 1) P W V ha hz (Limited.const (-B)) hF
      (fun Q => by simpa using (abs_le.mp (h Q)).1)
    rw [observed_const,one_mul,one_mul] at hh
    exact hh
  · exact observed_le P W V ha hz hF fun Q => (abs_le.mp (h Q)).2

include hd hw in
omit [DecidableEq L] in
theorem slope_cap (sm : Small (t/n) b) (hz : 0 ≤ z) :
    |clockSlope M W H n t z| ≤ timeCap d b := by
  have hn := count_pos n
  have hh := observed_abs (M.iid n) (W.column n) (MarkFlow.site H n) hn.le hz
    (rawCap_nonneg n hd sm.hpos) (raw_control M hd hw sm)
  rw [clockSlope,abs_div,abs_of_pos (pow_pos hn 2),div_le_iff₀ (pow_pos hn 2)]
  apply hh.trans
  have hc := coinCap_pos hd sm.hpos
  have he := cost_pos hd sm.hpos
  rw [rawCap,mul_comm]
  apply mul_le_mul _ (edge_square n) (Nat.cast_nonneg _) (timeCap_pos hd sm.hpos).le
  unfold timeCap
  linarith

include hd hw in
omit [DecidableEq L] in
theorem price_initial (sm : Small (t/n) b) (hz : 0 ≤ z) :
    priceGraph M W H n t z-priceGraph M W H n 0 z ∈ Set.Icc 0 (t*timeCap d b) := by
  have hn := count_pos n
  have h₀ : M.rawD (n := n) 0 = fun _ => 0 := funext (raw_start M)
  have hr := raw_upper M hd hw sm
  have ht : 0 ≤ t := by
    have := mul_pos sm.pos hn
    rw [div_mul_cancel₀ _ hn.ne'] at this
    exact this.le
  have hc := coinCap_pos hd sm.hpos
  have hL : Limited (M.rawD (n := n) t) :=
    ⟨n*(t*coinCap d b),by positivity,fun Q => by
      rw [abs_of_nonneg (hr Q).1];exact (hr Q).2⟩
  rw [priceGraph,priceGraph,h₀,observed_const,zero_div,add_zero,add_sub_cancel_left]
  constructor
  · exact div_nonneg (observed_nonneg _ _ _ hn.le hz hL fun Q => (hr Q).1) hn.le
  · rw [div_le_iff₀ hn]
    apply (observed_le _ _ _ hn.le hz hL fun Q => (hr Q).2).trans
    have he := cost_pos hd sm.hpos
    have h₁ : coinCap d b ≤ timeCap d b := by
      unfold timeCap
      have := sq_nonneg (2*b+1)
      linarith
    calc
      _ = t*coinCap d b*n := by ring
      _ ≤ _ := by gcongr

include hd hw in
omit [DecidableEq L] in
/-- At small density the price is nearly the same for all sizes. -/
theorem price_start {m : ℕ} [NeZero m] (sm : Small (t/n) b) (sm' : Small (t/m) b) (hz : 0 ≤ z) :
    |priceGraph M W H n t z-priceGraph M W H m t z| ≤ 2*(t*coinCap d b) := by
  have hu (a i) := (hw a i).2
  have hb {k : ℕ} [NeZero k] (sk : Small (t/k) b) {O : Type _} [Fintype O] (V : Side L O) :
      |V.graphPrice M t (M.iid k)/k-V.cost M.centre| ≤ t*coinCap d b := by
    have hk := count_pos k
    have hr := raw_upper M hd hw sk
    rw [Side.graphPrice,column_iid_info,add_div,mul_div_cancel_left₀ _ hk.ne',add_sub_cancel_left,
      abs_div,abs_of_pos hk,div_le_iff₀ hk]
    apply (abs_expect_le _ (B := k*(t*coinCap d b)) _).trans_eq (mul_comm _ _)
    intro y
    rw [abs_of_nonneg (hr _).1]
    exact (hr _).2
  have hl {k : ℕ} [NeZero k] (sk : Small (t/k) b) :
      Tendsto (fun p => (augmented W H 1 z p).graphPrice M t (M.iid k)/k) (𝓝[>] 0)
        (𝓝 (priceGraph M W H k t z)) := by
    have hh := (total_price_limit M sk W H hu 1 hz).div_const (k:ℝ)
    rwa [mul_div_cancel_left₀ _ (count_pos k).ne'] at hh
  apply le_of_tendsto ((hl sm).sub (hl sm')).abs
  filter_upwards with p
  have h₁ := hb sm (augmented W H 1 z p)
  have h₂ := hb sm' (augmented W H 1 z p)
  rw [abs_le] at *
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

include hd hw in
omit [DecidableEq L] in
theorem time_deriv (hz : 0 ≤ z) (ht : t ∈ Set.Ioo (0:ℝ) T) (hT : Small (T/n) b) :
    HasDerivAt (fun v => priceGraph M W H n v z) (clockSlope M W H n t z) t :=
  clock_density_deriv M W H hd hw hz ht hT

theorem small_time (hT : Small (T/n) b) {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) T) : Small (u/n) b :=
  hT.reduce (div_pos hu.1 (count_pos n)) (div_le_div_of_nonneg_right hu.2 (count_pos n).le)

include hd hw in
omit [DecidableEq L] in
/-- The price is Lipschitz in the density with one constant for all sizes and experiments. -/
theorem time_lip (hz : 0 ≤ z) (hT : Small (T/n) b) (hs : s ∈ Set.Ico (0:ℝ) T)
    (ht : t ∈ Set.Ico (0:ℝ) T) :
    |priceGraph M W H n t z-priceGraph M W H n s z| ≤ timeCap d b*|t-s| := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm t s]
    exact this ht hs (le_of_not_ge h)
  rcases h.eq_or_lt with h'|h'
  · simp [h']
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  rcases hs.1.eq_or_lt with h₀|h₀
  · subst h₀
    have hh := price_initial M W H hd hw (small_time hT ⟨h',ht.2.le⟩) hz
    rw [abs_of_nonneg hh.1,sub_zero,mul_comm]
    exact hh.2
  · obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope (fun v => priceGraph M W H n v z) _ h'
      (fun x hx => (time_deriv M W H hd hw hz ⟨h₀.trans_le hx.1,hx.2.trans_lt ht.2⟩
        hT).continuousAt.continuousWithinAt)
      (fun x hx => time_deriv M W H hd hw hz ⟨h₀.trans hx.1,hx.2.trans ht.2⟩ hT)
    have hc := slope_cap M W H hd hw (small_time hT ⟨h₀.trans hξ.1,(hξ.2.trans ht.2).le⟩) hz
    have hp := sub_pos.mpr h'
    rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hc
    exact hc

include hd hw in
omit [DecidableEq L] in
/-- The secant to the left of a point is bounded by the slope at the point. -/
theorem time_upper (hz : 0 ≤ z) (sm : Small (t/n) b) (hs : 0 < s) (hst : s < t) :
    priceGraph M W H n t z-priceGraph M W H n s z ≤
      (t-s)*(clockSlope M W H n t z+2*(t*edgeCost d b)/n) := by
  have hn := count_pos n
  have hb := M.edge_box (n := n) hw
  have hc := cost_pos hd sm.hpos
  have ss := small_time sm (u := s) ⟨hs,hst.le⟩
  have hg := raw_control M hd hw sm
  have hL (v : ℝ) (sv : Small (v/n) b) : Limited (M.rawD (n := n) v) := by
    rw [← M.network_info sv (fun a i => (hw a i).2)]
    exact bound_exists _
  let E := 2*(Fintype.card (Edge n):ℝ)*(t/n*edgeCost d b)
  have hE : 0 ≤ E := by have := sm.pos;unfold E;positivity
  have hp : 0 ≤ (t-s)/n := div_nonneg (sub_nonneg.mpr hst.le) hn.le
  have key (Q : FiniteLaw (Labels n L)) :
      M.rawD t Q ≤ M.rawD s Q+(t-s)/n*(M.rawG t Q+E) := by
    have h₁ := (sandwich Q hd sm hb (div_pos hs hn) (div_lt_div_of_pos_right hst hn)).2
    have h₂ := (abs_le.mp (rate_error Q hd sm hb)).1
    have h₃ : t/n-s/n = (t-s)/n := (sub_div _ _ _).symm
    rw [h₃] at h₁
    have h₄ := mul_le_mul_of_nonneg_left (show prediction Q (M.weights n) (t/n)+
      (Fintype.card (Edge n):ℝ)*(t/n*edgeCost d b) ≤ M.rawG t Q+E by
        unfold rawG E
        linarith only [h₂]) hp
    unfold rawD
    linarith only [h₁,h₄]
  have hF : Limited (M.rawG (n := n) t) := ⟨_,rawCap_nonneg n hd sm.hpos,hg⟩
  have hsum : Limited (fun Q : FiniteLaw (Labels n L) => M.rawD s Q+(t-s)/n*(M.rawG t Q+E)) := by
    obtain ⟨A,hA,ha⟩ := hL s ss
    obtain ⟨B,hB,hb'⟩ := hF
    refine ⟨A+(t-s)/n*(B+E),by positivity,fun Q => ?_⟩
    apply (abs_add_le _ _).trans (add_le_add (ha Q) _)
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hb' Q) (abs_of_nonneg hE).le)) hp
  have h₁ := observed_compare (C := 1) (D := 1) (M.iid n) (W.column n) (MarkFlow.site H n)
    hn.le hz (hL t sm) hsum (fun Q => by simpa only [one_mul] using key Q)
  have h₂ : observed (M.iid n) (W.column n) (MarkFlow.site H n) n
      (fun Q => M.rawD s Q+(t-s)/n*(M.rawG t Q+E)) z =
      observed (M.iid n) (W.column n) (MarkFlow.site H n) n (M.rawD s) z+
        (t-s)/n*(observed (M.iid n) (W.column n) (MarkFlow.site H n) n (M.rawG t) z+E) := by
    have e₁ := sum_values (M.iid n) (W.column n) (MarkFlow.site H n) hsum n z
    have e₂ := sum_values (M.iid n) (W.column n) (MarkFlow.site H n) (hL s ss) n z
    have e₃ := sum_values (M.iid n) (W.column n) (MarkFlow.site H n) hF n z
    have e₄ := sum_values (M.iid n) (W.column n) (MarkFlow.site H n)
      (Limited.const (X := Labels n L) E) n z
    rw [observed_const] at e₄
    apply e₁.unique
    have h := e₂.add ((e₃.add e₄).mul_left ((t-s)/n))
    convert h using 1
    funext k
    have hv : MarkFlow.values (M.iid n) (W.column n) (MarkFlow.site H n)
        (fun Q => M.rawD s Q+(t-s)/n*(M.rawG t Q+E)) k =
        MarkFlow.values (M.iid n) (W.column n) (MarkFlow.site H n) (M.rawD s) k+
          (t-s)/n*(MarkFlow.values (M.iid n) (W.column n) (MarkFlow.site H n) (M.rawG t) k+
            MarkFlow.values (M.iid n) (W.column n) (MarkFlow.site H n) (fun _ => E) k) := by
      simp only [MarkFlow.values,condition,expect_add,expect_mul_left]
    rw [hv]
    ring
  rw [one_mul,one_mul,h₂] at h₁
  have h₃ : E ≤ (n:ℝ)*(2*(t*edgeCost d b)) := by
    have h₅ := mul_le_mul_of_nonneg_right (edge_square n)
      (show 0 ≤ 2*(t/n*edgeCost d b) by have := sm.pos;positivity)
    calc
      E = (Fintype.card (Edge n):ℝ)*(2*(t/n*edgeCost d b)) := by unfold E;ring
      _ ≤ _ := h₅
      _ = _ := by field_simp
  rw [priceGraph,priceGraph,add_sub_add_left_eq_sub,← sub_div,div_le_iff₀ hn,clockSlope]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hp
  have h₅ : (t-s)*(observed (M.iid n) (W.column n) (MarkFlow.site H n) n (M.rawG t) z/(n:ℝ)^2+
      2*(t*edgeCost d b)/n)*n = (t-s)/n*(observed (M.iid n) (W.column n) (MarkFlow.site H n) n
        (M.rawG t) z+n*(2*(t*edgeCost d b))) := by
    field_simp
  rw [h₅]
  linarith only [h₁,h₄]

omit [DecidableEq L] in
theorem slope_cont (hsm : Small (t/n) b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hd : 0 < d) :
    Continuous (clockSlope M W H n t) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ((observed_deriv (M.iid n) (W.column n) (MarkFlow.site H n) n
    (rawCap_nonneg n hd hsm.hpos) (raw_control M hd hw hsm) z).continuousAt).div_const _

include hd hw in
/-- The density derivative of an average over the strengths. -/
theorem avg_time_deriv {h : ℝ} (hh : 0 ≤ h) (ht : t ∈ Set.Ioo (0:ℝ) T) (hT : Small (T/n) b) :
    HasDerivAt (fun v => avg (priceGraph M W H n v) h)
      (∫ y, clockSlope M W H n t (h*exp y) ∂soft) t := by
  have hu (a i) := (hw a i).2
  have hz (y : ℝ) : 0 ≤ h*exp y := mul_nonneg hh (exp_pos y).le
  have hi (v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) T) :
      Integrable (fun y => priceGraph M W H n v (h*exp y)) soft :=
    (clock_price M W H (small_time hT ⟨hv.1,hv.2.le⟩) hu).value_int hh
  have hs : Set.Ioo (0:ℝ) T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hc : Continuous fun y => clockSlope M W H n t (h*exp y) :=
    (slope_cont M W H (small_time hT ⟨ht.1,ht.2.le⟩) hw hd).comp
      (continuous_const.mul continuous_exp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := soft)
    (F := fun v y => priceGraph M W H n v (h*exp y))
    (F' := fun v y => clockSlope M W H n v (h*exp y)) (bound := fun _ => timeCap d b)
    hs ?_ (hi t ht) hc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with v hv
    exact (hi v hv).aestronglyMeasurable
  · filter_upwards with y v hv
    exact slope_cap M W H hd hw (small_time hT ⟨hv.1,hv.2.le⟩) (hz y)
  · filter_upwards with y v hv
    exact time_deriv M W H hd hw (hz y) hv hT

end Rate
end Visibility

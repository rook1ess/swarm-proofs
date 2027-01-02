module
public import Visibility.RateTime
public import Visibility.RateExpand

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The price of one more rare binary mark at every vertex. To first order it is the
probe at the mean law of the messages.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] {Y : Type v} [Fintype Y]
  {Z : Type*} [Fintype Z] (M : SBM L) (W : Side L Y) (H : Side L Z)
  {n : ℕ} {d b s t z : ℝ} {g : L → ℝ}

omit [DecidableEq L] in
theorem linear_range (h : ReplicaMetric.Box d b g) (u : Msg L) :
    linearTest g u ∈ Set.Icc d b := by
  have ht : ∑ a, u.val a = 1 := u.property.2
  have hp := u.property.1
  unfold linearTest
  constructor
  · calc
      d = ∑ a, d*u.val a := by rw [← Finset.mul_sum,ht,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a).1 (hp a)
  · calc
      _ ≤ ∑ a, b*u.val a := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a).2 (hp a)
      _ = b := by rw [← Finset.mul_sum,ht,mul_one]

omit [DecidableEq L] in
theorem offset_linear (s : ℝ) (g : L → ℝ) (u : Msg L) :
    linearTest (offset s g) u = 1+s*(1-linearTest g u) := by
  have ht : ∑ a, u.val a = 1 := u.property.2
  unfold linearTest offset
  simp only [add_mul,one_mul,Finset.sum_add_distrib,ht,mul_assoc,sub_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib]

theorem entropy_square {x : ℝ} (hx : 0 < x) : Λ x ≤ (x-1)^2 := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hx.le
  unfold Λ
  linarith [sq (x-1)]

omit [Fintype L] [DecidableEq L] in
/-- A mark with strength s is admissible as soon as s is small. -/
theorem mark_admissible (hd : 0 < d) (hg : ReplicaMetric.Box d b g) (hs : 0 < s)
    (h₁ : s*(b+1) ≤ 1-d) (h₂ : s*(b+1) ≤ b-1) : Admissible d b s g := by
  refine ⟨hd,hs,hg,fun a => ?_⟩
  have hx := hg a
  unfold offset
  constructor <;> nlinarith [hx.1,hx.2,mul_le_mul_of_nonneg_left hx.2 hs.le,
    mul_le_mul_of_nonneg_left hx.1 hs.le,mul_pos hs hd]

def probeCap (b : ℝ) := (2*b+1)^2+(b+1)^2

section cost
variable (h : Admissible d b s g) (u w : Msg L)
include h

omit [DecidableEq L] in
theorem probe_pos : 0 < linearTest g u := h.hd.trans_le (linear_range h.hg u).1

omit [DecidableEq L] in
theorem probe_small (hb : 1 ≤ b) : Λ (linearTest g u) ∈ Set.Icc 0 ((2*b+1)^2) := by
  have hx := linear_range h.hg u
  have hd := h.hd
  refine ⟨Λ_nonneg (probe_pos h u),(le_abs_self _).trans (lambda_range hd hb
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)⟩

omit [DecidableEq L] in
theorem offset_small : Λ (linearTest (offset s g) u) ∈ Set.Icc 0 (s^2*(b+1)^2) := by
  have hx := linear_range h.ho u
  have hy := linear_range h.hg u
  have hd := h.hd
  refine ⟨Λ_nonneg (hd.trans_le hx.1),(entropy_square (hd.trans_le hx.1)).trans ?_⟩
  rw [offset_linear,add_sub_cancel_left,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact sq_le_sq' (by linarith [hy.2]) (by linarith [hy.1,hy.2])

omit [DecidableEq L] in
theorem mark_cost_upper (_hb : 1 ≤ b) :
    (binarySide h).cost u ≤ s*Λ (linearTest g u)+s^2*(b+1)^2 := by
  have he := binary_cost h u
  have hp := (binarySide h).cost_nonneg u
  have hs := h.hs
  nlinarith [(offset_small h u).2,mul_nonneg hs.le hp]

omit [DecidableEq L] in
theorem mark_cost_lower (hb : 1 ≤ b) :
    s*Λ (linearTest g u)-s^2*(2*b+1)^2 ≤ (binarySide h).cost u := by
  have he := binary_cost h u
  have hs := h.hs
  have h₁ := probe_small h u hb
  have h₂ := (offset_small h u).1
  have h₃ : 0 < 1+s := by linarith
  apply le_of_mul_le_mul_left _ h₃
  rw [he]
  nlinarith [mul_nonneg hs.le (mul_nonneg hs.le (sub_nonneg.mpr h₁.2)),
    mul_nonneg (mul_nonneg hs.le (mul_nonneg hs.le hs.le)) (sq_nonneg (2*b+1))]

omit [DecidableEq L] in
theorem mark_cost_gap (hb : 1 ≤ b) :
    (binarySide h).cost u-(binarySide h).cost w ≤
      s*(width d b*|linearTest g u-linearTest g w|)+s^2*(b+1)^2 := by
  have h₁ := binary_cost h u
  have h₂ := binary_cost h w
  have hd := h.hd
  have hs := h.hs
  have hu := linear_range h.hg u
  have hw := linear_range h.hg w
  have hl := (le_abs_self _).trans (lambda_lip hd hb
    (x := linearTest g u) (y := linearTest g w) ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hw.1],by linarith [hw.2]⟩)
  have h₃ := (offset_small h u).2
  have h₄ := (offset_small h w).1
  have hR : 0 ≤ s*(width d b*|linearTest g u-linearTest g w|)+s^2*(b+1)^2 := by
    have := width_pos hd (zero_lt_one.trans_le hb)
    positivity
  have h₅ : (1+s)*((binarySide h).cost u-(binarySide h).cost w) ≤
      s*(width d b*|linearTest g u-linearTest g w|)+s^2*(b+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl hs.le]
  by_contra! hc
  nlinarith [mul_pos hs (lt_of_le_of_lt hR hc)]

omit [DecidableEq L] in
theorem mark_average (hb : 1 ≤ b) (μ : Law L) :
    (binarySide h).average μ ∈ Set.Icc (s*readout μ g-s^2*(2*b+1)^2)
      (s*readout μ g+s^2*(b+1)^2) := by
  have hc : Continuous fun u : Msg L => Λ (linearTest g u) := (lam g).continuous
  have hi := compact_int (μ := μ.toMeasure) hc
  have hj := compact_int (μ := μ.toMeasure) (binarySide h).cost_cont
  unfold Side.average readout
  constructor
  · have hh := integral_mono ((hi.const_mul s).sub (integrable_const (s^2*(2*b+1)^2))) hj
      (fun u => mark_cost_lower h u hb)
    rw [integral_sub' (hi.const_mul s) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hh
    exact hh
  · have hh := integral_mono hj ((hi.const_mul s).add (integrable_const (s^2*(b+1)^2)))
      (fun u => mark_cost_upper h u hb)
    rw [integral_add' (hi.const_mul s) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hh
    exact hh

end cost

section blank
variable (h : Admissible d b s g) [NeZero n]
include h

omit [Fintype L] [DecidableEq L] [NeZero n] in
theorem blank_weight (x : Labels n L) (hs : s*b ≤ 1) :
    (((binarySide h).column n).kernel x).weight (fun _ => false) ∈ Set.Icc (1-n*(s*b)) 1 := by
  have hp := h.hs
  have hd := h.hd
  have he (a : L) : ((binarySide h).kernel a).weight false = 1-s*g a/(1+s) := by
    change 1/(1+s)*(1+s*(1-g a)) = _
    field_simp
    ring
  have hr (a : L) : 1-s*b ≤ ((binarySide h).kernel a).weight false ∧
      ((binarySide h).kernel a).weight false ≤ 1 := by
    have hg := h.hg a
    rw [he]
    have h₀ : 0 ≤ s*g a := mul_nonneg hp.le (hd.le.trans hg.1)
    have h₁ : 0 ≤ s*g a/(1+s) := by positivity
    have h₂ : s*g a/(1+s) ≤ s*b := (div_le_self h₀ (by linarith)).trans
      (mul_le_mul_of_nonneg_left hg.2 hp.le)
    constructor <;> linarith
  change (∏ i, ((binarySide h).kernel (x i)).weight false) ∈ _
  constructor
  · have hh := one_add_mul_le_pow (a := -(s*b)) (by linarith) n
    have hq : ∏ _i : Fin n, (1+-(s*b)) ≤ ∏ i, ((binarySide h).kernel (x i)).weight false :=
      Finset.prod_le_prod₀ (fun i _ => by linarith) fun i _ => by linarith [(hr (x i)).1]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hq
    linarith
  · exact Finset.prod_le_one₀ (fun i _ => ((binarySide h).kernel (x i)).nonneg _)
      fun i _ => (hr (x i)).2

omit [DecidableEq L] [NeZero n] in
theorem blank_mean (Q : FiniteLaw (Labels n L)) (hs : n*(s*b) ≤ 1/2) (hs' : s*b ≤ 1)
    {f : Labels n L → ℝ} (hb : 0 ≤ b) (hf : ∀ x, |f x| ≤ b) :
    |(Q.posterior ((binarySide h).column n).kernel (fun _ => false)).expect f-Q.expect f| ≤
      2*b*(n*(s*b)) := by
  let K := ((binarySide h).column n).kernel
  let y₀ : Fin n → Bool := fun _ => false
  let p := (Q.output K).weight y₀
  let E := (Q.posterior K y₀).expect f
  have he : p*E = Q.expect (fun x => (K x).weight y₀*f x) := obs_eval Q K y₀ f
  have hw (x) := blank_weight (n := n) h x hs'
  have hp : p ∈ Set.Icc (1-n*(s*b)) 1 := by
    change Q.expect (fun x => (K x).weight y₀) ∈ _
    constructor
    · rw [← Q.expect_const (1-n*(s*b))]
      exact expect_mono _ fun x => (hw x).1
    · rw [← Q.expect_const 1]
      exact expect_mono _ fun x => (hw x).2
  have hδ : 0 ≤ n*(s*b) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.hs.le hb)
  have hd : p*(E-Q.expect f) = Q.expect (fun x => ((K x).weight y₀-p)*f x) := by
    rw [mul_sub,he,← expect_mul_left,← expect_sub]
    exact expect_congr _ fun x => by ring
  have hh : |p*(E-Q.expect f)| ≤ n*(s*b)*b := by
    rw [hd]
    apply abs_expect_le
    intro x
    rw [abs_mul]
    have hx := hw x
    apply mul_le_mul _ (hf x) (abs_nonneg _) hδ
    change |((((binarySide h).column n).kernel x).weight fun _ => false)-p| ≤ _
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hp.1,hp.2]
  rw [abs_mul,abs_of_nonneg (by linarith [hp.1] : 0 ≤ p)] at hh
  change |E-Q.expect f| ≤ _
  have hp' : 1/2 ≤ p := by linarith [hp.1]
  nlinarith [abs_nonneg (E-Q.expect f),mul_le_mul_of_nonneg_right hp' (abs_nonneg (E-Q.expect f))]

def columnCap (n : ℕ) (d b : ℝ) := (n:ℝ)*(2*b^2*width d b+b*probeCap b)+(b+1)^2

/-- The information in a column of rare marks is almost additive. -/
theorem mark_column (hb : 1 ≤ b) (hs : n*(s*b) ≤ 1/2) (hs₁ : s ≤ 1) (hs' : s*b ≤ 1)
    (Q : FiniteLaw (Labels n L)) :
    ((binarySide h).column n).info Q ≤
      n*((MarkFlow.site (binarySide h) n).info Q+s^2*columnCap n d b) := by
  let B := binarySide h
  let K := (B.column n).kernel
  let y₀ : Fin n → Bool := fun _ => false
  let F := fun Q : FiniteLaw (Labels n L) => B.average (emp Q)
  have hn := count_pos n
  have hb₀ : 0 < b := by linarith
  have hp := h.hs
  have hw₀ := width_pos h.hd hb₀
  have hF (R) : F R ∈ Set.Icc 0 (s*probeCap b) := by
    refine ⟨integral_nonneg fun u => B.cost_nonneg u,?_⟩
    have hh := integral_mono (μ := (emp R).toMeasure) (compact_int B.cost_cont)
      (integrable_const (s*probeCap b)) (fun u => by
        have h₁ := mark_cost_upper h u hb
        have h₂ := (probe_small h u hb).2
        change B.cost u ≤ s*probeCap b
        unfold probeCap
        nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le,
          mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hs₁) (sq_nonneg (b+1)))])
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  have hx := (B.column_upper Q)
  let p := (Q.output K).weight y₀
  have hpr : p ∈ Set.Icc (1-n*(s*b)) 1 := by
    change Q.expect (fun x => (K x).weight y₀) ∈ _
    constructor
    · rw [← Q.expect_const (1-n*(s*b))]
      exact expect_mono _ fun x => (blank_weight (n := n) h x hs').1
    · rw [← Q.expect_const 1]
      exact expect_mono _ fun x => (blank_weight (n := n) h x hs').2
  have h₁ : condition K F Q ≤ F (Q.posterior K y₀)+n*(s*b)*(s*probeCap b) := by
    have hm : condition K F Q ≤ (Q.output K).expect
        (fun y => s*probeCap b+(if y = y₀ then F (Q.posterior K y₀)-s*probeCap b else 0)) := by
      apply expect_mono
      intro y
      split
      · next he => rw [he];linarith
      · linarith [(hF (Q.posterior K y)).2]
    apply hm.trans
    rw [expect_add,expect_const]
    have he : (Q.output K).expect (fun y => if y = y₀ then F (Q.posterior K y₀)-s*probeCap b else 0) =
        p*(F (Q.posterior K y₀)-s*probeCap b) := by
      simp [expect,p]
    rw [he]
    have h₂ := hF (Q.posterior K y₀)
    nlinarith [hpr.1,hpr.2,mul_nonneg (sub_nonneg.mpr hpr.2) h₂.1,
      mul_le_mul_of_nonneg_right (sub_le_comm.mp hpr.1) (h₂.1.trans h₂.2)]
  have h₂ : F (Q.posterior K y₀) ≤ F Q+(s*(width d b*(2*b*(n*(s*b))))+s^2*(b+1)^2) := by
    have hs₂ (R : FiniteLaw (Labels n L)) : n*F R = ∑ i : Fin n, B.cost (SBM.vertex i R) := by
      change n*B.average (emp R) = _
      rw [← B.sum_info]
      exact Finset.sum_congr rfl fun i _ => B.at_info R i
    have hv (R : FiniteLaw (Labels n L)) (i : Fin n) :
        linearTest g (SBM.vertex i R) = R.expect fun x => g (x i) :=
      msg_sum R (labelsAt n i) g
    have hi (i : Fin n) : B.cost (SBM.vertex i (Q.posterior K y₀)) ≤ B.cost (SBM.vertex i Q)+
        (s*(width d b*(2*b*(n*(s*b))))+s^2*(b+1)^2) := by
      have hg := mark_cost_gap h (SBM.vertex i (Q.posterior K y₀)) (SBM.vertex i Q) hb
      have hq := blank_mean h Q hs hs' (f := fun x => g (x i)) hb₀.le (fun x => by
        have := h.hg (x i)
        have hd := h.hd
        rw [abs_of_nonneg (hd.le.trans this.1)]
        exact this.2)
      rw [hv,hv] at hg
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hw₀.le) hp.le
      change B.cost _-B.cost _ ≤ _ at hg
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
    rw [Finset.sum_add_distrib,← hs₂,← hs₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_add] at hsum
    exact le_of_mul_le_mul_left hsum hn
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ hn.le
  rw [site_info]
  change condition K F Q ≤ F Q+_
  unfold columnCap
  linarith only [h₁,h₂,show s*(width d b*(2*b*(n*(s*b))))+s^2*(b+1)^2+n*(s*b)*(s*probeCap b) =
    s^2*((n:ℝ)*(2*b^2*width d b+b*probeCap b)+(b+1)^2) by ring]

end blank

variable [NeZero n]

omit [DecidableEq L] in
/-- Exact price of an extra experiment at every vertex. -/
theorem extra_price {O : Type*} [Fintype O] (B : Side L O) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (z : ℝ) :
    priceGraph M (W.append B) H n t z = priceGraph M W H n t z+
      observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n (B.column n).info z/n := by
  rw [priceGraph_eq M sm (W.append B) H hu,priceGraph_eq M sm W H hu,← field_extra]
  let A := M.network sm hu
  have hi : (baseData M (W.append B) sm hu).Iso ((B.column n).append (baseData M W sm hu)) :=
    (((Side.Iso.refl A).prod (W.column_append B n).symm).trans
      (Side.Iso.assoc A (W.column n) (B.column n)).symm).trans (Side.Iso.comm _ _)
  have hc (k : ℕ) : charges (M.iid n) (baseData M (W.append B) sm hu) (MarkFlow.site H n) k =
      charges (M.iid n) ((B.column n).append (baseData M W sm hu)) (MarkFlow.site H n) k :=
    (hi.prod (Side.Iso.refl _)).info_eq _
  unfold fieldPrice
  rw [funext hc]

theorem mark_price (h : Admissible d b s g) (hb : 1 ≤ b) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (hz : 0 ≤ z) (hs : n*(s*b) ≤ 1/2) (hs₁ : s ≤ 1)
    (hs' : s*b ≤ 1) :
    priceGraph M (W.append (binarySide h)) H n t z-priceGraph M W H n t z ∈
      Set.Icc (s*readout (clockLaw M W H n t z) g-s^2*(2*b+1)^2)
        (s*readout (clockLaw M W H n t z) g+s^2*((b+1)^2+columnCap n d b)) := by
  let B := binarySide h
  have hn := count_pos n
  have hL : Limited (B.column n).info := bound_exists _
  have hL' : Limited (MarkFlow.site B n).info := bound_exists _
  have he := score_from_mean M W H sm hu hz B
  have ha := mark_average h hb (clockLaw M W H n t z)
  rw [extra_price M W H B sm hu,add_sub_cancel_left]
  constructor
  · rw [le_div_iff₀ hn]
    have hh := observed_compare (C := n) (D := 1) (M.iid n) (baseData M W sm hu)
      (MarkFlow.site H n) hn.le hz hL' hL (fun Q => by
        rw [one_mul,site_info]
        exact B.column_lower Q)
    rw [he,one_mul] at hh
    have h₁ := mul_le_mul_of_nonneg_left ha.1 hn.le
    linarith
  · rw [div_le_iff₀ hn]
    have hc : Limited (fun Q : FiniteLaw (Labels n L) =>
        (MarkFlow.site B n).info Q+s^2*columnCap n d b) := by
      obtain ⟨A,hA,hq⟩ := hL'
      exact ⟨A+|s^2*columnCap n d b|,by positivity,fun Q =>
        (abs_add_le _ _).trans (add_le_add (hq Q) le_rfl)⟩
    have hh := observed_compare (C := 1) (D := n) (M.iid n) (baseData M W sm hu)
      (MarkFlow.site H n) hn.le hz hL hc (fun Q => by
        rw [one_mul]
        exact mark_column h hb hs hs₁ hs' Q)
    have hadd : observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
        (fun Q => (MarkFlow.site B n).info Q+s^2*columnCap n d b) z =
        B.average (clockLaw M W H n t z)+s^2*columnCap n d b := by
      have e₁ := sum_values (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) hc n z
      have e₂ := sum_values (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) hL' n z
      have e₃ := sum_values (M.iid n) (baseData M W sm hu) (MarkFlow.site H n)
        (Limited.const (X := Labels n L) (s^2*columnCap n d b)) n z
      rw [observed_const] at e₃
      rw [he] at e₂
      apply e₁.unique
      convert e₂.add e₃ using 1
      funext k
      simp only [MarkFlow.values,condition,expect_add]
      ring
    rw [hadd,one_mul] at hh
    have h₁ := mul_le_mul_of_nonneg_left ha.2 hn.le
    linarith

def markCost (d b : ℝ) := 2*b^2/d

omit [DecidableEq L] [Fintype L] in
theorem mark_moment (h : Admissible d b s g) (hb : 1 ≤ b) (_hs₁ : s ≤ 1) :
    MomentBound (binarySide h) (exp (markCost d b*s)) := by
  intro x a
  have hd := h.hd
  have hp := h.hs
  have hx := h.hg x
  have ha := h.hg a
  have ox := h.ho x
  have hgx := hd.trans_le hx.1
  have hox := hd.trans_le ox.1
  have h₁ : 0 < 1+s := by linarith
  have hq : (g a-g x)^2 ≤ b^2 := by
    apply sq_le_sq'
    · linarith [hx.2,ha.1]
    · linarith [ha.2,hx.1]
  have he : MarkFlow.cross (binarySide h) x a a =
      1+(s*((g a-g x)^2/g x)+s^2*((g a-g x)^2/offset s g x))/(1+s) := by
    unfold MarkFlow.cross expect
    rw [Fintype.sum_bool]
    unfold MarkFlow.shift
    change s/(1+s)*g x*(s/(1+s)*g a/(s/(1+s)*g x)*(s/(1+s)*g a/(s/(1+s)*g x)))+
      1/(1+s)*(1+s*(1-g x))*(1/(1+s)*(1+s*(1-g a))/(1/(1+s)*(1+s*(1-g x)))*
        (1/(1+s)*(1+s*(1-g a))/(1/(1+s)*(1+s*(1-g x))))) = _
    unfold offset at hox ⊢
    field_simp
    ring
  rw [he]
  have h₂ : (g a-g x)^2/g x ≤ b^2/d :=
    div_le_div₀ (by positivity) hq hd hx.1
  have h₃ : (g a-g x)^2/offset s g x ≤ b^2/d :=
    div_le_div₀ (by positivity) hq hd ox.1
  have h₄ : 0 ≤ b^2/d := by positivity
  have h₅ : (s*((g a-g x)^2/g x)+s^2*((g a-g x)^2/offset s g x))/(1+s) ≤ 2*b^2/d*s := by
    rw [div_le_iff₀ h₁]
    have e : 2*b^2/d*s*(1+s) = 2*(b^2/d)*(s*(1+s)) := by ring
    rw [e]
    have hs₂ : 0 ≤ s^2 := sq_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left h₃ hs₂,
      mul_nonneg h₄ hp.le,mul_nonneg h₄ hs₂]
  exact (add_le_add le_rfl h₅).trans ((add_comm _ _).trans_le (add_one_le_exp _))

omit [DecidableEq L] [Fintype L] in
theorem append_moment {O : Type*} [Fintype O] (B : Side L O) {C D : ℝ}
    (hW : MomentBound W C) (hB : MomentBound B D) : MomentBound (W.append B) (C*D) := by
  intro x a
  rw [append_cross]
  exact mul_le_mul (hW x a) (hB x a) (cross_nonneg _ _ _)
    ((cross_nonneg _ _ _).trans (hW x a))

end Rate
end Visibility

module
public import Visibility.RateFar
public import Visibility.RateSmooth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Convergence of all laws near a contact, and path stability of the limit. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u

section weights

def leftWeight (y : ℝ) := min 1 (max 0 (-2-y))
def rightWeight (y : ℝ) := min 1 (max 0 (y-2))

theorem left_cont : Continuous leftWeight := by unfold leftWeight;fun_prop
theorem right_cont : Continuous rightWeight := by unfold rightWeight;fun_prop
theorem left_range (y : ℝ) : leftWeight y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem right_range (y : ℝ) : rightWeight y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem weight_mass {w : ℝ → ℝ} (hw : Continuous w) (hr : ∀ y, w y ∈ Set.Icc (0:ℝ) 1) :
    Integrable w soft :=
  Spread.bounded_int hw (A := 1) fun y => by rw [abs_of_nonneg (hr y).1];exact (hr y).2

theorem left_pos : 0 < ∫ y, leftWeight y ∂soft :=
  soft_pos left_cont (fun y => (left_range y).1) (weight_mass left_cont left_range) (y₀ := -3)
    (by unfold leftWeight;norm_num)

theorem right_pos : 0 < ∫ y, rightWeight y ∂soft :=
  soft_pos right_cont (fun y => (right_range y).1) (weight_mass right_cont right_range) (y₀ := 3)
    (by unfold rightWeight;norm_num)

theorem left_zero {y : ℝ} (h : -2 ≤ y) : leftWeight y = 0 := by
  unfold leftWeight
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

theorem right_zero {y : ℝ} (h : y ≤ 2) : rightWeight y = 0 := by
  unfold rightWeight
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

theorem far_power {q l κ v : ℝ} {i : ℕ} (hq : 0 < q) (hκ : 0 < κ) (hl : κ*q^8 ≤ l)
    (hq' : q^8 ≤ κ^3) (hv : v ≤ q^(32*(i+1))) : v ≤ l^(3*(i+1)) := by
  apply hv.trans
  calc
    _ = (q^8)^(i+1)*q^(24*(i+1)) := by rw [← pow_mul,← pow_add];ring_nf
    _ ≤ (κ^3)^(i+1)*q^(24*(i+1)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' _) (by positivity)
    _ = (κ*q^8)^(3*(i+1)) := by rw [mul_pow,← pow_mul,← pow_mul];ring_nf
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _

end weights

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r : ℝ}
  {U : Ultrafilter ℕ}

omit [DecidableEq L] in
omit [Nonempty L] in
theorem refines_limit {x y : ℕ → M.Domain} {x₀ y₀ : M.Domain} (hx : Tendsto x U (𝓝 x₀))
    (hy : Tendsto y U (𝓝 y₀)) (h : ∀ i, Astra.Refines (x i).val (y i).val) :
    Astra.Refines x₀.val y₀.val := by
  intro f hf
  let F : C(Msg L,ℝ) := ⟨f,hf.1⟩
  exact le_of_tendsto_of_tendsto' (((Star.eval_cont F).tendsto x₀.val).comp (law_tendsto hx))
    (((Star.eval_cont F).tendsto y₀.val).comp (law_tendsto hy)) fun i => h i f hf

omit [DecidableEq L] in
omit [Nonempty L] in
theorem domain_limit (x : ℕ → M.Domain) : ∃ x₀, Tendsto x U (𝓝 x₀) := by
  have : Nonempty M.Domain := ⟨x 0⟩
  exact ⟨(U.map x).lim,(U.map x).le_nhds_lim⟩

omit [DecidableEq L] in
omit [Nonempty L] in
theorem law_identify (hd : 0 < d) (hb : d < b) {x : ℕ → M.Domain} {ξ : M.Domain}
    (h : ∀ g, ReplicaMetric.Box d b g →
      Tendsto (fun i => readout (x i).val g) U (𝓝 (readout ξ.val g))) :
    Tendsto x U (𝓝 ξ) := by
  obtain ⟨ζ,hζ⟩ := domain_limit (U := U) x
  have he : ζ = ξ := by
    apply Subtype.ext
    apply readout_identifies M hd ζ.property ξ.property hb
    intro g hg
    exact tendsto_nhds_unique (((Star.eval_cont (lam g)).tendsto ζ.val).comp (law_tendsto hζ))
      (h g hg)
  rw [← he]
  exact hζ

namespace Contact
variable {D T h₁ H₁ C₃ c₁ K C₀ t : ℝ} {I : Type u} [Fintype I] {R : I → Side L Bool}

/-- The path near the contact strength stays close to its mean. -/
theorem near_readout (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
    (hb : d ≤ b) (hr : 1 < r) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : pathRate d b r < 1)
    (e : Estimates c hd hw r K) {g : L → ℝ} (hg : ReplicaMetric.Box d b g) {z : ℝ}
    (hz : c.h/4 ≤ z) (hz' : z ≤ 3*c.h) (hz₁ : z ≤ 1) :
    |readout (netLaw M c.W (simultaneous R) (c.n+1) c.t z).val g-readout (c.nu hw).val g| ≤
      (1/(∫ y, leftWeight y ∂soft)+1/∫ y, rightWeight y ∂soft)*
        (readCost d b r*((1+K)*c.err hd hw r)) := by
  have hh := c.strength
  have hu (a i) := (hw a i).2
  have hX := e.pos
  let X := c.err hd hw r
  have hXne : X ≠ 0 := hX.ne'
  let P := readCost d b r
  let law := (netLaw M c.W (simultaneous R) (c.n+1) c.t z).val
  have hP : 0 ≤ P := by
    have h₁ := decay_nonneg hd hb r
    have h₂ := row_rate hd hb hs
    unfold P readCost tableCost
    have : 0 ≤ (1-decay d b r)⁻¹ := inv_nonneg.mpr (by linarith)
    have hb₀ := hd.trans_le hb
    positivity
  have hsp := lam_supported hd hg
  have hrad (y : ℝ) : |readout (c.path y).val g-readout (c.nu hw).val g| ≤
      P*(X+1/X*radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2) := by
    have h₁ := read_bound (kills_gap M (c.path y).property (c.nu hw).property) hd hb hr.le hs hg
    refine (h₁ : |_| ≤ _).trans (mul_le_mul_of_nonneg_left ?_ hP)
    let ρ := radius (gap (c.path y).val (c.nu hw).val) hd b r
    change ρ ≤ X+1/X*ρ^2
    have e' : X+1/X*ρ^2-ρ = ((X-ρ)^2+X*ρ)/X := by field_simp;ring
    have hρ : 0 ≤ ρ := radius_nonneg _ hd hb hr.le
    have : 0 ≤ ((X-ρ)^2+X*ρ)/X := by positivity
    linarith
  have hint : Integrable (fun y => P*(X+1/X*radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2))
      soft := ((integrable_const X).add ((c.spread_int hd hw hb hr).const_mul (1/X))).const_mul P
  have hval : ∫ y, P*(X+1/X*radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2) ∂soft ≤
      P*((1+K)*X) := by
    rw [integral_const_mul,integral_add (integrable_const X)
      ((c.spread_int hd hw hb hr).const_mul (1/X)),integral_const_mul,integral_const,
      probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left _ hP
    have h₁ := e.near
    change c.spreadSize hd hw r ≤ K*X^2 at h₁
    have h₂ : 1/X*c.spreadSize hd hw r ≤ 1/X*(K*X^2) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₃ : 1/X*(K*X^2) = K*X := by field_simp
    change X+1/X*c.spreadSize hd hw r ≤ _
    linarith
  have hcomb {w : ℝ → ℝ} (hw₀ : Continuous w) (hr₀ : ∀ y, w y ∈ Set.Icc (0:ℝ) 1)
      (hp : 0 < ∫ y, w y ∂soft) {v : ℝ} (hv : ∀ y, w y*v ≤
        w y*|readout (c.path y).val g-readout (c.nu hw).val g|) :
      v ≤ 1/(∫ y, w y ∂soft)*(P*((1+K)*X)) := by
    have h₁ := integral_mono ((weight_mass hw₀ hr₀).mul_const v) hint (fun y => by
      refine (hv y).trans (le_trans ?_ (hrad y))
      exact mul_le_of_le_one_left (abs_nonneg _) (hr₀ y).2)
    rw [integral_mul_const] at h₁
    have h₂ := h₁.trans hval
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
    linarith
  have hlow := hcomb left_cont left_range left_pos (v := readout (c.nu hw).val g-readout law g)
    (fun y => by
      rcases le_total (-2) y with hy|hy
      · rw [left_zero hy,zero_mul,zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (left_range y).1
        have h₁ : exp y ≤ 1/4 := by
          have h₂ : exp y ≤ exp (-2) := exp_le_exp.mpr hy
          have h₃ : (4:ℝ) ≤ exp 2 := by
            have h₄ := Real.add_one_le_exp (1:ℝ)
            have h₅ : exp 2 = exp 1*exp 1 := by rw [← exp_add];norm_num
            nlinarith
          have h₄ : exp (-2) = 1/exp 2 := by rw [exp_neg,one_div]
          rw [h₄] at h₂
          exact h₂.trans (one_div_le_one_div_of_le (by norm_num) h₃)
        have h₂ : c.field y ≤ z := (min_le_left _ _).trans
          ((mul_le_mul_of_nonneg_left h₁ hh.le).trans (by linarith))
        have h₃ := clock_mono M c.W (simultaneous R) c.small₄ hu (c.field_range y).1 h₂ _ hsp
        change readout (c.path y).val g ≤ readout law g at h₃
        have h₄ := neg_abs_le (readout (c.path y).val g-readout (c.nu hw).val g)
        linarith)
  have hup := hcomb right_cont right_range right_pos (v := readout law g-readout (c.nu hw).val g)
    (fun y => by
      rcases le_total y 2 with hy|hy
      · rw [right_zero hy,zero_mul,zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (right_range y).1
        have h₁ : 3 ≤ exp y := by
          have h₂ := Real.add_one_le_exp y
          linarith
        have h₂ : z ≤ c.field y := le_min (hz'.trans (by nlinarith)) hz₁
        have h₃ := clock_mono M c.W (simultaneous R) c.small₄ hu (by linarith : 0 ≤ z) h₂ _ hsp
        change readout law g ≤ readout (c.path y).val g at h₃
        have h₄ := le_abs_self (readout (c.path y).val g-readout (c.nu hw).val g)
        linarith)
  have hK : 0 ≤ P*((1+K)*X) := by
    have h₁ := e.pos.le.trans e.top
    have h₂ : 0 ≤ (1+K)*X := mul_nonneg (by linarith) e.pos.le
    exact mul_nonneg hP h₂
  have hl₀ := left_pos
  have hr₀ := right_pos
  have n₁ : 0 ≤ 1/(∫ y, leftWeight y ∂soft)*(P*((1+K)*X)) := by positivity
  have n₂ : 0 ≤ 1/(∫ y, rightWeight y ∂soft)*(P*((1+K)*X)) := by positivity
  change |readout law g-_| ≤ _*(P*((1+K)*X))
  rw [abs_le,add_mul]
  constructor <;> linarith

variable {c : ℕ → Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁} {hd : 0 < d}
  {hw : ∀ a i, M.kernel a i ∈ Set.Icc d b}

theorem strength_zero (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) :
    Tendsto (fun i => (c i).h) U (𝓝 0) := by
  have h := hX.const_mul K
  rw [mul_zero] at h
  exact squeeze_zero (fun i => (c i).strength.le) (fun i => (e i).width) h

theorem scale_zero (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) :
    Tendsto (fun i => (c i).q^8) U (𝓝 0) := by
  have h := hX.pow 4
  rw [zero_pow (by norm_num)] at h
  refine squeeze_zero (fun i => by have := (c i).scale;positivity) (fun i => ?_) h
  have h₁ := (e i).amp
  have h₂ : (c i).q^4 ≤ (c i).A*(c i).q^4 :=
    le_mul_of_one_le_left (by have := (c i).scale;positivity) (c i).amp
  have h₃ := pow_le_pow_left₀ (by have := (c i).scale;positivity) (h₂.trans h₁) 2
  rw [← pow_mul,← pow_mul] at h₃
  exact h₃

/-- The scale of the smaller network is eventually below the strength. -/
theorem scale_strength (hb : d ≤ b) (hr : 1 ≤ r) (e : ∀ i, Estimates (c i) hd hw r K)
    (hA : Tendsto (fun i => (c i).A) U atTop) :
    ∀ᶠ i in (U : Filter ℕ), (c i).q^4 ≤ (c i).h := by
  have hK : 0 ≤ K := (e 0).pos.le.trans (e 0).top
  let B := K*(K+2*b)
  have hb₀ := hd.trans_le hb
  have hB : 0 ≤ B := by unfold B;positivity
  filter_upwards [hA.eventually_gt_atTop ((4*B)^2)] with i hi
  by_contra! hc
  have hq := pow_pos (c i).scale 4
  have hh := (c i).strength
  have h₁ : B < √(c i).A*(1/4) := by
    have h₂ : 4*B < √(c i).A := Real.lt_sqrt_of_sq_lt hi
    linarith
  have h₂ : 1/2 ≤ (c i).q^4/((c i).q^4+(c i).h) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h₃ : √(c i).A*(1/4) ≤ lift (c i).A (c i).q (c i).h := by
    unfold lift
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have h₄ : (1/2:ℝ)^2 ≤ ((c i).q^4/((c i).q^4+(c i).h))^2 :=
      pow_le_pow_left₀ (by norm_num) h₂ 2
    have h₅ : 0 ≤ (c i).q^3/√((c i).h+(c i).q^4) := by have := (c i).scale;positivity
    linarith
  have h₄ := (e i).lift
  have h₅ : K*((c i).err hd hw r+(c i).gapSize hd hw r) ≤ B :=
    mul_le_mul_of_nonneg_left (add_le_add (e i).top (gap_cap hd hb hr _ _)) hK
  linarith

end Contact
end Rate
end Visibility

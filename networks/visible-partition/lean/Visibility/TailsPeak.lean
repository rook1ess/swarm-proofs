module
public import Visibility.ColumnIso
public import Visibility.GatedChannel
public import Visibility.EntropyLower
public import Visibility.RateUpper

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The largest potential of a steady law as a function of the channel, and how it
changes when a further channel is added. -/

set_option linter.unusedSectionVars false

namespace Side
open MeasureTheory Real Pin
variable {L Y Z R : Type*} [Fintype L] [Fintype Y] [Fintype Z] [Fintype R]
  (W : Side L Y) (V : Side L Z)

section convex

theorem cost_supported : Supported W.cost := by
  refine ⟨W.cost_cont,fun u => ?_⟩
  refine ⟨fun a => ∑ y, (W.kernel a).weight y*log (W.ratio y u),?_,fun v => ?_⟩
  · rw [W.linear (fun y _ => log (W.ratio y u)) u]
    simp only [linear_const]
    rfl
  · rw [W.linear (fun y _ => log (W.ratio y u)) v]
    simp only [linear_const]
    have h := Pin.kl_nonneg (q := W.prob v) (r := W.prob u) (fun y => W.weight_pos y v)
      (fun y => W.weight_pos y u)
    have he : Pin.KL (W.prob v) (W.prob u) = W.cost v-∑ y, W.weight y v*log (W.ratio y u) := by
      rw [cost_formula,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h₁ := (W.weight_pos y v).ne'
      have h₂ := (W.weight_pos y u).ne'
      have h₃ := (W.full y).ne'
      change W.weight y v*log (W.weight y v/W.weight y u) = _
      unfold ratio
      rw [log_div h₁ h₂,log_div h₁ h₃,log_div h₂ h₃]
      ring
    linarith

theorem average_mono {μ ν : Law L} (h : Astra.Refines μ ν) : W.average μ ≤ W.average ν :=
  h _ W.cost_supported

theorem average_nonneg (μ : Law L) : 0 ≤ W.average μ := integral_nonneg fun u => W.cost_nonneg u

theorem average_le {c : ℝ} (h : ∀ u, W.cost u ≤ c) (μ : Law L) : W.average μ ≤ c := by
  have := integral_mono (μ := μ.toMeasure) (compact_int W.cost_cont) (integrable_const c) h
  rwa [integral_const,probReal_univ,one_smul] at this

theorem test_mono {f g : Msg L → ℝ} (h : ∀ u, f u ≤ g u) (u : Msg L) : W.test f u ≤ W.test g u :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h _) (W.weight_pos y u).le

theorem test_const (c : ℝ) (u : Msg L) : W.test (fun _ => c) u = c := by
  rw [test,← Finset.sum_mul,W.total,one_mul]

theorem test_sub (f g : Msg L → ℝ) (u : Msg L) :
    W.test (fun v => f v-g v) u = W.test f u-W.test g u := by
  simp only [test,mul_sub,Finset.sum_sub_distrib]

theorem test_abs {f : Msg L → ℝ} {c : ℝ} (h : ∀ u, |f u| ≤ c) (u : Msg L) : |W.test f u| ≤ c := by
  have h₁ := W.test_mono (fun v => (abs_le.mp (h v)).1) u
  have h₂ := W.test_mono (fun v => (abs_le.mp (h v)).2) u
  rw [test_const] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

end convex

section iso
variable {W} {V}

theorem Iso.weight_eq (e : W.Iso V) (y : Y) (u : Msg L) : W.weight y u = V.weight (e.e y) u :=
  Finset.sum_congr rfl fun a _ => congrArg (· * u.val a) (e.channel a y)

theorem Iso.posterior_eq (e : W.Iso V) (y : Y) (u : Msg L) :
    W.posterior y u = V.posterior (e.e y) u := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (W.weight_pos y u).ne'
  rw [W.bayes,e.weight_eq,V.bayes,e.channel]

theorem Iso.test_eq (e : W.Iso V) (f : Msg L → ℝ) (u : Msg L) : W.test f u = V.test f u := by
  apply Fintype.sum_equiv e.e
  intro y
  rw [e.weight_eq,e.posterior_eq]

theorem Iso.cost_eq (e : W.Iso V) (u : Msg L) : W.cost u = V.cost u := by
  rw [← W.coord_info u,← V.coord_info u,e.info_eq]

theorem Iso.fuse_eq (e : W.Iso V) (μ : Law L) : W.fuse μ = V.fuse μ := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [W.fuse_eval _ f.continuous,V.fuse_eval _ f.continuous]
  simp only [e.test_eq]

variable (M : SBM L) {t : ℝ}

theorem Iso.operator_eq (e : W.Iso V) (ht : 0 ≤ t) (x : M.Domain) :
    W.operator M ht x = V.operator M ht x := Subtype.ext (e.fuse_eq _)

theorem Iso.steady_iff (e : W.Iso V) (ht : 0 ≤ t) (x : M.Domain) :
    W.Steady M ht x ↔ V.Steady M ht x := by
  unfold Steady
  rw [e.operator_eq]

theorem Iso.potential_eq (e : W.Iso V) (ht : 0 ≤ t) (x : M.Domain) :
    W.potential M t x.val = V.potential M t x.val := by
  rw [potential,potential,W.psi_formula M ht,V.psi_formula M ht]
  simp only [e.cost_eq]

end iso

section peak
variable (M : SBM L) {t : ℝ} (ht : 0 ≤ t)

/-- A steady law of maximal potential. -/
def Best (x : M.Domain) : Prop := W.Steady M ht x ∧
  ∀ y, W.Steady M ht y → W.potential M t y.val ≤ W.potential M t x.val

/-- The largest potential of a steady law. -/
def peak : ℝ := W.potential M t (Classical.choose (W.max_steady M ht)).val

theorem peak_ge {y : M.Domain} (hy : W.Steady M ht y) : W.potential M t y.val ≤ W.peak M ht :=
  (Classical.choose_spec (W.max_steady M ht)).2 y hy

theorem best_exists : ∃ x, W.Best M ht x := W.max_steady M ht

variable {W V M ht}

theorem Best.peak {x : M.Domain} (h : W.Best M ht x) : W.potential M t x.val = W.peak M ht :=
  le_antisymm (W.peak_ge M ht h.1) (h.2 _ (Classical.choose_spec (W.max_steady M ht)).1)

theorem best_of_peak {x : M.Domain} (h : W.Steady M ht x)
    (hp : W.peak M ht ≤ W.potential M t x.val) : W.Best M ht x :=
  ⟨h,fun _ hy => (W.peak_ge M ht hy).trans hp⟩

theorem Iso.best (e : W.Iso V) {x : M.Domain} (h : W.Best M ht x) : V.Best M ht x := by
  refine ⟨(e.steady_iff M ht x).mp h.1,fun y hy => ?_⟩
  rw [← e.potential_eq M ht,← e.potential_eq M ht]
  exact h.2 y ((e.steady_iff M ht y).mpr hy)

theorem Iso.peak_eq (e : W.Iso V) : W.peak M ht = V.peak M ht := by
  obtain ⟨x,hx⟩ := W.best_exists M ht
  rw [← hx.peak,← (e.best hx).peak,e.potential_eq M ht]

variable (W V)

/-- A further channel adds at least its information under a best law. -/
theorem peak_gain {x : M.Domain} (h : W.Best M ht x) :
    W.peak M ht+V.average x.val ≤ (W.append V).peak M ht := by
  obtain ⟨y,hy,he⟩ := W.steady_append V M ht h.1
  rw [h.peak] at he
  exact he.trans ((W.append V).peak_ge M ht hy)

/-- A further channel adds at most its information under a best law of both. -/
theorem peak_loss {y : M.Domain} (h : (W.append V).Best M ht y) :
    (W.append V).peak M ht ≤ W.peak M ht+V.average y.val := by
  have h₁ : ((W.append V).operator M ht y).val = V.fuse (W.operator M ht y).val :=
    W.append_fuse V _
  have h₂ : Astra.Refines (W.operator M ht y).val y.val := by
    have h₃ := V.fuse_ge (W.operator M ht y).val
    rw [← h₁] at h₃
    rwa [show (W.append V).operator M ht y = y from h.1] at h₃
  obtain ⟨x,hx,he⟩ := W.orbit_fixed M ht y (Or.inr h₂)
  rw [← h.peak,W.append_potential V M ht]
  exact add_le_add (he.trans (W.peak_ge M ht hx)) (V.average_mono h₂)

variable (M ht)

theorem peak_mono : W.peak M ht ≤ (W.append V).peak M ht := by
  obtain ⟨x,hx⟩ := W.best_exists M ht
  exact (le_add_of_nonneg_right (V.average_nonneg _)).trans (W.peak_gain V hx)

theorem peak_cap {c : ℝ} (h : ∀ u, V.cost u ≤ c) : (W.append V).peak M ht ≤ W.peak M ht+c := by
  obtain ⟨y,hy⟩ := (W.append V).best_exists M ht
  exact (W.peak_loss V hy).trans (add_le_add le_rfl (V.average_le h _))

theorem peak_late (U : Side L R) {c : ℝ} (h : ∀ u, V.cost u ≤ c) :
    ((W.append V).append U).peak M ht ≤ (W.append U).peak M ht+c := by
  rw [(Iso.rotate W V U).peak_eq]
  exact (W.append U).peak_cap V M ht h

end peak

section limit
variable {Y : Type} [Fintype Y] (W : Side L Y) (M : SBM L) {t : ℝ}

theorem peak_limit (ht : 0 < t) :
    Tendsto (fun n : ℕ => W.observedKL M t n) atTop (𝓝 (W.peak M ht.le)) := by
  apply Metric.tendsto_atTop'.mpr
  intro ε hε
  have h₁ := W.observed_lower M ht (half_pos hε)
  have h₂ := W.upper_limit M ht (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h₃,x,hx,h₄⟩ := hN n hn.le
  obtain ⟨y,hy⟩ := W.best_exists M ht.le
  have h₅ := h₃ t ht le_rfl y hy.1
  rw [hy.peak] at h₅
  have h₆ := W.peak_ge M ht.le hx
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end limit

end Side
end Visibility

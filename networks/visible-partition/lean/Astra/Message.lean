module

public import Astra.Above
public import Astra.Poisson
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Astra

open MeasureTheory

/-- The subtype presentation gives the coordinatewise topology and its Borel σ-algebra. -/
abbrev Msg (L : Type*) [Fintype L] :=
  {v : L → ℝ // (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1}

variable {L : Type*} [Fintype L]

instance msgCompact : CompactSpace (Msg L) := by
  change CompactSpace ↥{v : L → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1}
  apply isCompact_iff_compactSpace.mp
  let s := Set.Icc (0 : L → ℝ) 1
  have hc : IsCompact s := isCompact_Icc
  apply hc.of_isClosed_subset
  · have he : {v : L → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1} =
        Set.Ici (0 : L → ℝ) ∩ {v | ∑ a, v a = 1} := rfl
    rw [he]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro u hu
    exact ⟨hu.1,fun a => (Finset.single_le_sum (f := u) (fun i _ => hu.1 i)
      (Finset.mem_univ a)).trans_eq hu.2⟩

theorem coord_cont (a : L) : Continuous (fun u : Msg L => u.val a) :=
  (continuous_apply a).comp continuous_subtype_val

def origin (L : Type*) [Fintype L] [Nonempty L] : Msg L :=
  ⟨fun _ => (qreal L)⁻¹, fun _ => (inv_pos.mpr (qpos L)).le, by
    simp [qreal, Fintype.card_ne_zero]⟩

abbrev Law (L : Type*) [Fintype L] := ProbabilityMeasure (Msg L)

def Centered (μ : Law L) : Prop :=
  ∀ a, ∫ u, u.val a ∂μ.toMeasure = (qreal L)⁻¹

def trivialLaw (L : Type*) [Fintype L] [Nonempty L] : Law L :=
  ⟨Measure.dirac (origin L),inferInstance⟩

theorem trivial_centered [Nonempty L] : Centered (trivialLaw L) := by
  intro a
  change (∫ u : Msg L, u.val a ∂Measure.dirac (origin L)) = _
  rw [integral_dirac]
  rfl

theorem compact_int {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

abbrev Children (L : Type*) [Fintype L] (k : ℕ) := Fin k → Msg L

def draws (μ : Law L) (k : ℕ) : Measure (Children L k) := Measure.pi (fun _ => μ.toMeasure)

instance probDraws (μ : Law L) (k : ℕ) : IsProbabilityMeasure (draws μ k) := by
  unfold draws
  infer_instance

namespace Sym

variable (S : Sym L) {k : ℕ}

def link (u v : Msg L) := 1 + S.r * (qreal L * (∑ a, u.val a * v.val a) - 1)

def row (a : L) (v : Msg L) := 1 + S.r * (qreal L * v.val a - 1)

theorem row_cont (a : L) : Continuous (S.row a) := by
  exact continuous_const.add (continuous_const.mul ((continuous_const.mul (coord_cont a)).sub continuous_const))

theorem link_cont : Continuous (fun z : Msg L × Msg L => S.link z.1 z.2) := by
  apply continuous_const.add
  apply continuous_const.mul
  apply Continuous.sub _ continuous_const
  apply continuous_const.mul
  exact continuous_finsetSum _ fun a _ => ((coord_cont a).comp continuous_fst).mul
    ((coord_cont a).comp continuous_snd)

theorem row_pos (a : L) (v : Msg L) : 0 < S.row a v := by
  have h : 0 ≤ qreal L := Nat.cast_nonneg _
  unfold row
  nlinarith [S.hr.2,mul_nonneg S.hr.1.le (mul_nonneg h (v.property.1 a))]

theorem link_rows (u v : Msg L) : S.link u v = ∑ a, u.val a * S.row a v := by
  have he (a : L) : u.val a * S.row a v =
      (1-S.r)*u.val a + (S.r*qreal L)*(u.val a*v.val a) := by unfold row; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,u.property.2]
  unfold link
  ring

theorem link_pos (u v : Msg L) : 0 < S.link u v := by
  have h : 0 ≤ qreal L := Nat.cast_nonneg _
  have ht : 0 ≤ ∑ a, u.val a * v.val a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) (v.property.1 a)
  unfold link
  nlinarith [S.hr.2,mul_nonneg S.hr.1.le (mul_nonneg h ht)]

def branch (a : L) (v : Children L k) := ∏ i, S.row a (v i)

theorem branch_pos (a : L) (v : Children L k) : 0 < S.branch a v :=
  Finset.prod_pos fun i _ => S.row_pos a (v i)

theorem branch_cont (a : L) : Continuous (S.branch (k := k) a) := by
  unfold branch
  exact continuous_finsetProd _ fun i _ => (S.row_cont a).comp (continuous_apply i)

variable [Nonempty L]

theorem row_mean {μ : Law L} (hm : Centered μ) (a : L) :
    ∫ v, S.row a v ∂μ.toMeasure = 1 := by
  have h1 : Integrable (fun v : Msg L => qreal L * v.val a) μ.toMeasure :=
    (compact_int (coord_cont a)).const_mul _
  have h2 : Integrable (fun v : Msg L => qreal L * v.val a - 1) μ.toMeasure := h1.sub (integrable_const (1 : ℝ))
  unfold row
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const_mul,
    integral_sub h1 (integrable_const _), integral_const_mul, hm a, mul_inv_cancel₀ (qpos L).ne']
  simp

theorem row_origin (a : L) : S.row a (origin L) = 1 := by
  simp [row, origin, (qpos L).ne']

theorem link_origin (u : Msg L) : S.link u (origin L) = 1 := by
  rw [link_rows]
  simp [row_origin, u.property.2]

theorem branch_mean {μ : Law L} (hm : Centered μ) (a : L) :
    ∫ v, S.branch a v ∂draws μ k = 1 := by
  unfold branch draws
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => S.row a)]
  simp only [S.row_mean hm, Finset.prod_const_one]

def norm (v : Children L k) := (∑ a, S.branch a v) / qreal L

theorem norm_pos (v : Children L k) : 0 < S.norm v :=
  div_pos (Finset.sum_pos (fun a _ => S.branch_pos a v) Finset.univ_nonempty) (qpos L)

omit [Nonempty L] in
theorem norm_cont : Continuous (S.norm (k := k)) := by
  unfold norm
  exact (continuous_finsetSum _ fun a _ => S.branch_cont a).div_const _

theorem norm_mean {μ : Law L} (hm : Centered μ) :
    ∫ v, S.norm v ∂draws μ k = 1 := by
  unfold norm
  rw [integral_div, integral_finsetSum _ (fun a _ => compact_int (S.branch_cont a))]
  simp [branch_mean _ hm, qreal, Fintype.card_ne_zero]

def root (v : Children L k) : Msg L :=
  ⟨fun a => S.branch a v / (qreal L * S.norm v),
    fun a => (div_pos (S.branch_pos a v) (mul_pos (qpos L) (S.norm_pos v))).le, by
      rw [← Finset.sum_div, norm, mul_div_cancel₀ _ (qpos L).ne']
      exact div_self (Finset.sum_pos (fun a _ => S.branch_pos a v) Finset.univ_nonempty).ne'⟩

theorem root_cont : Continuous (S.root (k := k)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun a => (S.branch_cont a).div
    (continuous_const.mul S.norm_cont) fun v => (mul_pos (qpos L) (S.norm_pos v)).ne'

theorem root_weight (v : Children L k) (a : L) :
    S.norm v * (S.root v).val a = S.branch a v / qreal L := by
  change S.norm v * (S.branch a v / (qreal L*S.norm v)) = _
  have := S.norm_pos v
  field_simp

theorem root_mean {μ : Law L} (hm : Centered μ) (a : L) :
    ∫ v, S.norm v * (S.root v).val a ∂draws μ k = (qreal L)⁻¹ := by
  simp only [root_weight, integral_div, S.branch_mean hm, one_div]

end Sym
end Astra

module

public import Astra.Remove

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Equiv

variable {L : Type*} [Fintype L]

def third (μ : Law L) (a b c : L) := ∫ u, bias a u * bias b u * bias c u ∂μ.toMeasure

def sqSignal (μ : Law L) := spread μ / (qreal L * (qreal L-1))

def skew (μ : Law L) := (∑ a, third μ a a a) / (qreal L * (qreal L-1))

theorem third_total (μ : Law L) (a b : L) : ∑ c, third μ a b c = 0 := by
  unfold third
  rw [← integral_finsetSum _ (f := fun c u => bias a u * bias b u * bias c u)
    (fun c _ => compact_int (((bias_cont a).mul (bias_cont b)).mul (bias_cont c)))]
  simp only [← Finset.mul_sum,bias_total,mul_zero,integral_zero]

theorem third_swap (μ : Law L) (a b c : L) : third μ a b c = third μ a c b := by
  unfold third
  simp_rw [mul_right_comm (bias a _) (bias b _) (bias c _)]

theorem third_rotate (μ : Law L) (a b c : L) : third μ a b c = third μ b c a := by
  unfold third
  exact integral_congr_ae <| Filter.Eventually.of_forall fun u => by ring

theorem second_invariant {μ : Law L} (h : Invariant μ) (σ : Perm L) (a b : L) :
    second μ (σ a) (σ b) = second μ a b :=
  h σ (fun u => bias a u*bias b u) ((bias_cont a).mul (bias_cont b))

theorem third_invariant {μ : Law L} (h : Invariant μ) (σ : Perm L) (a b c : L) :
    third μ (σ a) (σ b) (σ c) = third μ a b c :=
  h σ (fun u => bias a u*bias b u*bias c u)
    (((bias_cont a).mul (bias_cont b)).mul (bias_cont c))

variable [Nontrivial L] [DecidableEq L] {μ : Law L}

theorem invariant_table (m : L → L → ℝ)
    (ho : ∀ σ : Perm L, ∀ a b, m (σ a) (σ b) = m a b)
    (hz : ∀ a, ∑ b, m a b = 0) (a b : L) :
    m a b = C a b * ((∑ i, m i i)/(qreal L * (qreal L - 1))) := by
  have hq := qpos L
  have hq' := qlarge L
  have hd (i) : m i i = m a a := by simpa only [swap_apply_left] using ho (swap a i) a a
  rw [Finset.sum_congr rfl (fun i _ => hd i), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ = C a b * (qreal L * m a a / _)
  by_cases he : a = b
  · subst b
    rw [C_same]
    field_simp
  have ht (i) : m a i = (if a = i then m a a - m a b else 0) + m a b := by
    by_cases hi : a = i
    · subst i
      simp
    · have h := ho (swap b i) a b
      rw [swap_apply_of_ne_of_ne he hi, swap_apply_left] at h
      simp [hi,h]
  have hs := hz a
  rw [Finset.sum_congr rfl (fun i _ => ht i),Finset.sum_add_distrib,Fintype.sum_ite_eq,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change m a a - m a b + qreal L*m a b = 0 at hs
  rw [C_other he]
  field_simp
  linarith

theorem second_sym (h : Invariant μ) (a b : L) :
    second μ a b = C a b * sqSignal μ :=
  invariant_table (second μ) (second_invariant h) (second_total μ) _ _

theorem third_sym (h : Invariant μ) (a b : L) :
    third μ a a b = C a b * skew μ :=
  invariant_table (fun i j => third μ i i j)
    (fun σ i j => third_invariant h σ i i j) (fun i => third_total μ i i) _ _

omit [DecidableEq L] in
theorem signal_nonneg (μ : Law L) : 0 ≤ sqSignal μ :=
  div_nonneg (spread_nonneg μ) (mul_pos (qpos L) (qlarge L)).le

omit [DecidableEq L] in
theorem spread_scale (μ : Law L) : spread μ = qreal L * (qreal L - 1) * sqSignal μ :=
  (mul_div_cancel₀ _ (mul_pos (qpos L) (qlarge L)).ne').symm

theorem diag_sym (h : Invariant μ) (a : L) :
    second μ a a = (qreal L-1)*sqSignal μ := by rw [second_sym h,C_same]

theorem third_bound (h : Invariant μ) (a b c : L) :
    |third μ a b c| ≤ qreal L*((qreal L-1)*sqSignal μ) := by
  let F := fun u : Msg L => bias a u*bias b u*bias c u
  have hi : Integrable F μ.toMeasure :=
    compact_int (((bias_cont a).mul (bias_cont b)).mul (bias_cont c))
  have hj (i : L) : Integrable (fun u => bias i u * bias i u) μ.toMeasure :=
    compact_int ((bias_cont i).mul (bias_cont i))
  have he (u : Msg L) : |F u| ≤ qreal L*
      ((bias a u*bias a u+bias b u*bias b u)/2) := by
    unfold F; rw [abs_mul, mul_comm]
    have hz : |bias a u * bias b u| ≤ (bias a u*bias a u+bias b u*bias b u)/2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (bias a u-bias b u),sq_nonneg (bias a u+bias b u)]
    exact mul_le_mul (Sym.bias_abs u c) hz (abs_nonneg _) (qpos L).le
  have hu := integral_mono hi.abs ((((hj a).add (hj b)).div_const (2:ℝ)).const_mul (qreal L)) he
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul, integral_div,integral_add (hj a) (hj b)] at hu
  apply (abs_integral_le_integral_abs.trans hu).trans_eq
  change qreal L*((second μ a a + second μ b b)/2) = _
  rw [diag_sym h,diag_sym h]
  ring

theorem skew_bound (h : Invariant μ) : |skew μ| ≤ qreal L * sqSignal μ := by
  let i : L := Classical.arbitrary L
  have hh := third_bound h i i i
  rw [third_sym h,C_same,abs_mul,abs_of_pos (qlarge L)] at hh
  exact le_of_mul_le_mul_left (by linarith) (qlarge L)

end Astra

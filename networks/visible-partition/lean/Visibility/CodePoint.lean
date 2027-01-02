module
public import Visibility.CodeFamily
public import Visibility.Compact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
open Real
variable {x y : Code} {k : ℕ}

/-- Four ternary digits with a gap between the two alternatives. -/
def data (x : Code) (i : Fin 4) (k : ℕ) := if x k i then (1/3:ℝ)^k else 0

theorem data_range (x : Code) (i : Fin 4) (k : ℕ) :
    data x i k ∈ Set.Icc (0:ℝ) ((1/3:ℝ)^k) := by
  unfold data
  split <;> constructor <;> first | exact le_rfl | positivity

theorem geometric : Summable (fun k : ℕ => (1/3:ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem data_summable (x : Code) (i : Fin 4) : Summable (data x i) :=
  Summable.of_nonneg_of_le (fun k => (data_range x i k).1)
    (fun k => (data_range x i k).2) geometric

def series (x : Code) (i : Fin 4) := ∑' k, data x i k

theorem series_cont (i : Fin 4) : Continuous (fun x => series x i) := by
  apply continuous_tsum (f := fun k x => data x i k) _ geometric
  · intro k x
    rw [Real.norm_eq_abs,abs_of_nonneg (data_range x i k).1]
    exact (data_range x i k).2
  intro k
  let f := fun b : Bool => if b then (1/3:ℝ)^k else 0
  exact (continuous_of_discreteTopology (f := f)).comp
    ((continuous_apply i).comp (continuous_apply k))

theorem series_range (x : Code) (i : Fin 4) :
    series x i ∈ Set.Icc (0:ℝ) (3/2) := by
  refine ⟨tsum_nonneg fun k => (data_range x i k).1,?_⟩
  apply ((data_summable x i).tsum_le_tsum (fun k => (data_range x i k).2) geometric).trans_eq
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)]
  norm_num

def shift (x : Code) : Code := fun k => x (k+1)

theorem series_next (x : Code) (i : Fin 4) :
    series x i = data x i 0 + 1/3*series (shift x) i := by
  have he (k) : data x i (k+1) = 1/3 * data (shift x) i k := by
    cases he : x (k+1) i <;> simp [data,shift,he,pow_succ']
  rw [series,(data_summable x i).tsum_eq_zero_add]
  simp only [he,tsum_mul_left,series]

theorem shift_diff (h : diverge x y (k+1)) : diverge (shift x) (shift y) k :=
  ⟨fun _ hi => h.1 _ (Nat.succ_lt_succ hi),h.2⟩

theorem distance_lower (h : diverge x y k) :
    ∃ i, 1/2*(1/3:ℝ)^k ≤ |series x i-series y i| := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2
    refine ⟨i,?_⟩
    rw [series_next x,series_next y,pow_zero]
    obtain ⟨hx,hx'⟩ := series_range (shift x) i
    obtain ⟨hy,hy'⟩ := series_range (shift y) i
    cases h₁ : x 0 i <;> cases h₂ : y 0 i <;>
      simp [data,h₁,h₂,le_abs] at hi ⊢ <;> first | left; linarith | right; linarith
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih (shift_diff h)
    have he : data x i 0 = data y i 0 := by rw [data,data,h.1 _ (by omega : 0 < k+1)]
    refine ⟨i,?_⟩
    rw [series_next x,series_next y,he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/3),pow_succ]
    linarith

def activation (x : Code) (i : Option (Fin 4)) : ℝ :=
  match i with
  | none => 17/20
  | some a => 4/5 + series x a/15

theorem activation_range (x : Code) (i) :
    activation x i ∈ Set.Icc (4/5:ℝ) (9/10) := by
  cases i with
  | none => norm_num [activation]
  | some i =>
    obtain ⟨hl,hu⟩ := series_range x i
    change 4/5+series x i/15 ∈ _
    constructor <;> linarith

theorem activation_cont (i) : Continuous (fun x => activation x i) := by
  cases i with
  | none => exact continuous_const
  | some a => exact continuous_const.add ((series_cont a).div_const _)

theorem activation_gap (h : diverge x y k) :
    ∃ i, 1/(30*3^k) ≤ |activation x i-activation y i| := by
  obtain ⟨i,hi⟩ := distance_lower h
  refine ⟨some i,?_⟩
  simp only [activation,add_sub_add_left_eq_sub,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<15)]
  rw [div_pow,one_pow] at hi
  linarith [show (1:ℝ)/(30*3^k) = 1/30*(1/3^k) by ring]

end NoFinest
end Visibility

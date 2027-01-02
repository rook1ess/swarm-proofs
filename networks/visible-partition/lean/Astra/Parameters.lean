module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Astra

noncomputable section

/-- Original parameters. We use the same construction for every nonempty
    finite alphabet. The strict KS statement will need five colours. -/
structure Rates where
  a : ℝ
  b : ℝ
  bpos : 0 < b
  gap : b < a

namespace Rates
variable (r : Rates) (q : ℕ)

def total := r.a + ((q : ℝ) - 1) * r.b
def degree := r.total q / q
def lam := (r.a - r.b) / r.total q

theorem total_pos (hq : 0 < q) : 0 < r.total q := by
  unfold total
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith [r.bpos, r.gap, mul_pos hq' r.bpos]

theorem degree_pos (hq : 0 < q) : 0 < r.degree q :=
  div_pos (r.total_pos q hq) (by exact_mod_cast hq)

theorem lam_mem (hq : 0 < q) : r.lam q ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨div_pos (sub_pos.mpr r.gap) (r.total_pos q hq), ?_⟩
  rw [lam, div_lt_one (r.total_pos q hq), total]
  nlinarith [mul_pos hq' r.bpos]

theorem same (hq : 0 < q) :
    r.degree q * (1 + r.lam q * ((q : ℝ) - 1)) = r.a := by
  have ht := (r.total_pos q hq).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold degree lam
  field_simp
  unfold total
  ring

theorem diff (hq : 0 < q) : r.degree q * (1 - r.lam q) = r.b := by
  have ht := (r.total_pos q hq).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold degree lam
  field_simp
  unfold total
  ring

end Rates
end
end Astra

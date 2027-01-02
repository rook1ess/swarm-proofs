module

public import Astra.RiskCap

@[expose] public section
noncomputable section
namespace Astra.Sym

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {n k : ℕ} [NeZero n] {m t M G g : ℝ}
def rowExponent (M : ℝ) := (6*M+1)*S.rowCost
def rowBound (M : ℝ) := M*S.markVar+S.edgeVar M*(24*S.shiftCost)
def extraBound := S.markVar*(4*S.upper^2)+(2*S.width)^2
def incrementCost (M : ℝ) :=
  Real.exp (S.rowExponent M)*(S.rowBound M+S.extraBound)

theorem rowBound_nonneg (hm : 0 ≤ M) : 0 ≤ S.rowBound M := by
  have := S.markVar_pos
  have := S.shiftCost_pos
  have := one_pos.trans_le S.upper_ge
  unfold rowBound edgeVar
  positivity

theorem extraBound_pos : 0 < S.extraBound := by
  have := S.markVar_pos
  have := S.width_pos
  unfold extraBound; positivity

theorem incrementCost_pos (hm : 0 ≤ M) : 0 < S.incrementCost M :=
  mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (S.rowBound_nonneg hm) S.extraBound_pos)

theorem exponent_le (hm : m ≤ n*M) (ht : t ≤ M) (hk : (k:ℝ) ≤ n*M) :
    m*(S.rowCost/n)+4*t*S.rowCost+S.rowCost/n+k*(S.rowCost/n) ≤ S.rowExponent M := by
  have hn := Grid.one n
  have hp := Grid.pos n
  have hc := S.rowCost_pos
  have he : n*M*(S.rowCost/n) = M*S.rowCost := by field_simp
  have h₁ := (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ S.rowCost/n)).trans_eq he
  have h₂ := (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ S.rowCost/n)).trans_eq he
  have h₃ : S.rowCost/n ≤ S.rowCost := div_le_self hc.le hn
  unfold rowExponent
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right ht hc.le]

theorem sensitivity_cap (hm : m ∈ Set.Icc (0:ℝ) (n*M)) (ht : t ∈ Set.Icc (0:ℝ) M)
    (hk : (k:ℝ) ∈ Set.Icc (1:ℝ) (n*M)) (hg : g ∈ Set.Icc (0:ℝ) G) :
    S.sensitivityCap n t m k g ≤ S.incrementCost M*(n*G+k) := by
  have hM := ht.1.trans ht.2
  have hG := hg.1.trans hg.2
  have hx := S.markVar_pos
  have hh := S.shiftCost_pos
  have hs := one_pos.trans_le S.upper_ge
  have hv := S.rowBound_nonneg hM
  have hn := Grid.pos n
  have hf := S.extraBound_pos
  have hc : m*S.markVar+n*S.edgeVar t*(24*S.shiftCost) ≤ n*S.rowBound M := by
    unfold rowBound edgeVar
    rw [mul_add (n:ℝ),← mul_assoc (n:ℝ) M,← mul_assoc (n:ℝ) (2*M*_ * _)]
    gcongr <;> first | exact hm.2 | exact ht.2
  have h₁ := mul_le_mul hc hg.2 hg.1 (mul_nonneg hn.le hv)
  have h₂ := le_mul_of_one_le_left (show 0 ≤ S.markVar*(4*S.upper^2) by positivity) hk.1
  have h₃ : 0 ≤ m*S.markVar+n*S.edgeVar t*(24*S.shiftCost) := by
    have := ht.1
    have := hm.1
    unfold edgeVar; positivity
  rw [sensitivityCap,incrementCost,mul_assoc (Real.exp _)]
  refine mul_le_mul (Real.exp_le_exp.mpr (S.exponent_le hm.2 ht.2 hk.2)) ?_ ?_
    (Real.exp_pos _).le
  · have h₄ := mul_nonneg hv (Nat.cast_nonneg (α := ℝ) k)
    have h₅ := mul_nonneg hf.le (mul_nonneg hn.le hG)
    unfold extraBound at *
    linarith only [h₁,h₂,h₄,h₅]
  · have := hg.1
    positivity

end Astra.Sym

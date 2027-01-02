module
public import Visibility.MomentResidual
public import Visibility.MomentPair

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open ScoreTest Net
variable {q r D : ℕ} {p x : Fin q → ℝ} {w y : Fin r → ℝ} {η d ε : ℝ}

/-- At a bounded number of atoms, a mass floor forces support coverage
from approximate moments. No spacing assumption on either support. -/
theorem cover (hq : q ≤ D) (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ a, η ≤ w a) (hη : 0 < η) (hd : 0 < d)
    (hm : ∀ k ≤ 2*D, |moment w y k - moment p x k| ≤ ε)
    (he : 4^q * ε < η * (d^2)^q) (i : Fin r) :
    ∃ a, |y i-x a| < d := by
  classical
  have hh := residual_error (m := moment w y) (m' := moment p x)
    (ε := ε) hx 0 (fun k hk => hm k (by omega))
  rw [residual_eq,residual_eq] at hh
  have hz (a : Fin q) : (∏ j, (x a-x j)^2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  simp only [pow_zero,mul_one,hz,mul_zero,Finset.sum_const_zero,sub_zero] at hh
  by_contra! h
  have h₁ (a : Fin q) : d^2 ≤ (y i-x a)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le (h a) 2
  have hp : (d^2)^q ≤ ∏ a, (y i-x a)^2 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => sq_nonneg _) (fun a _ => h₁ a)
  have hu := Finset.single_le_sum (f := fun j => w j*∏ a, (y j-x a)^2)
    (fun j _ => mul_nonneg (hη.le.trans (hw j)) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ i)
  exact he.not_ge ((mul_le_mul (hw i) hp (by positivity) (hη.le.trans (hw i))).trans
    (hu.trans ((le_abs_self _).trans hh)))

def tolerance (D : ℕ) (p d : ℝ) := p*(d^2)^D / 4^D

theorem tolerance_pos (D : ℕ) (hη : 0 < η) (hd : 0 < d) : 0 < tolerance D η d := by
  unfold tolerance; positivity

theorem cover_uniform (hq : q ≤ D) (hx : ∀ a, x a ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ a, η ≤ w a) (hη : 0 < η) (hd : 0 < d) (hd' : d ≤ 1)
    (hε : 0 ≤ ε) (hm : ∀ k ≤ 2*D, |moment w y k - moment p x k| ≤ ε)
    (he : ε < tolerance D η d) (i : Fin r) : ∃ a, |y i-x a| < d := by
  refine cover hq hx hw hη hd hm ?_ i
  have ht : 4^D * ε < η*(d^2)^D := (lt_div_iff₀' (by positivity : (0:ℝ) < 4^D)).mp he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hq) hε)
    (ht.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg _)
      (pow_le_one₀ hd.le hd') hq) hη.le))

end RecoveryFit
end Visibility

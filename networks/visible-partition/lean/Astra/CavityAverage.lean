module

public import Astra.CavitySplit

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal Binary

variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y]
    {n : ℕ} [NeZero n] {i : Fin n} {S : Sym L} {B : Signal (Labels n L) Y}
    {P : RootPlan L} {t : ℝ} {A : Supply L}

def Sym.cavityCost (S : Sym L) (t y : ℝ) :=
  Real.exp (y*((S.replaceCost*S.amplification)^2-1)) *
    (Real.exp (6*t*S.upper)*(6*S.upper^2))

namespace PartitionAt
variable (U : PartitionAt S i B P) (s : Small (t/n) S.upper)

theorem weighted_corr (hP : P.Valid S n A) :
    P.flags.expect (fun j => S.replaceCost^P.count j*
      (S.model.iid n).after (U.core t j) S.decorrelation) ≤
    Real.sqrt (S.cavityCost t A.mass * S.gainNoise (S.data B s) 1) := by
  let p := S.model.iid n
  let N := Direction.noisy S n
  let f j := (S.replaceCost*S.amplification)^P.count j
  let w j := p.after (U.core t j) (fun r => r.after (S.freshStar i (P.read j).send t) N.corr)
  let g j := Real.sqrt (Real.exp (6*t*S.upper)*w j)
  have hn j : 0 ≤ w j := p.after_nonneg _ fun r => r.after_nonneg _ N.corr_nonneg
  have h₁ := zero_le_one.trans S.replaceCost_ge
  have h₂ := zero_le_one.trans S.amplification_ge
  have he (j : P.I) :
      S.replaceCost^P.count j*p.after (U.core t j) S.decorrelation ≤ f j*g j := by
    unfold f g
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h₁ _)
    have hh := U.corr_cavity s hP j
    apply ((p.output (U.core t j)).expect_sqrt_le _ fun _ => N.corr_nonneg _).trans
    apply (Real.sqrt_le_sqrt hh).trans_eq
    rw [mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg h₂ _)]
  apply (P.flags.expect_mono he).trans
  apply Real.le_sqrt_of_sq_le
  apply (P.flags.expect_mul_sq_le f g).trans
  have hf : P.flags.expect (fun j => f j^2) ≤
      Real.exp (A.mass*((S.replaceCost*S.amplification)^2-1)) := by
    have h := hP.exponential (one_le_pow₀ (n := 2)
      (one_le_mul_of_one_le_of_one_le S.replaceCost_ge S.amplification_ge))
    simpa only [f,← pow_mul,mul_comm (2:ℕ)] using! h
  have hg : P.flags.expect (fun j => g j^2) =
      Real.exp (6*t*S.upper)*p.after (S.data B s).send N.corr := by
    have hz j : g j^2 = Real.exp (6*t*S.upper)*w j :=
      Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (hn j))
    simp only [hz,expect_mul_left]
    rw [show p.after (S.data B s).send N.corr = _ from U.full s N.corr]
  apply (mul_le_mul hf (hg.le.trans
    (mul_le_mul_of_nonneg_left (S.posterior_corr (S.data B s)) (Real.exp_pos _).le))
    (P.flags.expect_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le).trans_eq
  unfold Sym.cavityCost
  ring

end PartitionAt
end Astra

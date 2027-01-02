module

public import Astra.IdleEvent

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary Signal

theorem idle_chance {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1/2) :
    Real.exp (-2*z) ≤ 1-z := by
  have ht := Real.add_one_le_exp (2*z)
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ 1-z),
    mul_le_mul_of_nonneg_left h₁ h₀]

variable {L Y : Type} [Fintype L] [Fintype Y] {n : ℕ} (i : Fin n)

def Signal.atSite (H : Signal L Y) : Signal (Labels n L) Y where
  base := H.base
  lr x := H.lr (x i)
  pos x := H.pos (x i)
  avg x := H.avg (x i)

namespace Sym
variable [Nontrivial L] [DecidableEq L] [NeZero n] (S : Sym L)
  {t : ℝ} (s : Small (t/n) S.upper)

include s in
theorem empty_star (x : Labels n L) :
    Real.exp (-2*t*S.upper) ≤ (S.model.star i t x).weight (fun _ => false) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let z := t/n*S.upper
  have he : -2*t*S.upper = ∑ _ : Fin n, -2*z := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold z; field_simp
  rw [he,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro j _
  have hw : padStar i (S.model.weights n x) j ∈ Set.Ioc (0:ℝ) S.upper := by
    rw [Model.padWeight]
    split
    · exact ⟨one_pos,S.upper_ge⟩
    · exact ⟨S.model.positive _ _,(S.model_limits _ _).2⟩
  have hu := mul_le_mul_of_nonneg_left hw.2 s.pos.le
  have hp := mul_pos s.pos hw.1
  apply (idle_chance (mul_nonneg s.pos.le s.hpos.le) s.sparse).trans
  simp only [coin,clip_eq hp.le (hu.trans (s.sparse.trans (by norm_num))),Bool.false_eq_true,↓reduceIte]
  exact sub_le_sub le_rfl hu

def amplification := S.upper/S.lower

omit [DecidableEq L] in
theorem amplification_ge : 1 ≤ S.amplification :=
  (one_le_div S.lower_pos).mpr (by unfold lower; linarith [S.hr.1,S.upper_ge])

include s in
theorem fresh_corr (p : FiniteLaw (Labels n L)) (H : Signal L Y) (d : ℕ)
    (hH : ∀ a y, H.lr a y ∈ Set.Icc (S.lower^d) (S.upper^d)) :
    (Direction.noisy S n).corr p ≤
      (S.amplification^d)^2*Real.exp (6*t*S.upper)*
      p.after (S.freshStar i H.send t) (Direction.noisy S n).corr := by
  let N := Direction.noisy S n
  let R := H.atSite i
  have he := (corr_read p N R (pow_pos S.lower_pos d)
    (pow_pos (one_pos.trans_le S.upper_ge) d) (fun x y => hH (x i) y)).1
  have ha (q : FiniteLaw (Labels n L)) : N.corr q ≤
      Real.exp (6*t*S.upper)*q.after (S.model.star i t) N.corr := by
    apply (corr_event q _ N (Real.exp_pos _) (S.empty_star i s)).trans_eq
    rw [← Real.exp_neg,← Real.exp_nat_mul,show (3:ℕ) * -(-2*t*S.upper) = (6:ℝ)*t*S.upper by
      push_cast; ring]
  rw [S.fresh_exact i s,after_parallel,mul_assoc,← after_mul,amplification,div_pow]
  exact he.trans (mul_le_mul_of_nonneg_left (p.after_mono R.send ha) (sq_nonneg _))

end Sym
end Astra

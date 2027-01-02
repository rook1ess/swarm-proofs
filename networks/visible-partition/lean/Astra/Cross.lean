module

public import Astra.Likelihood

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

theorem coin_cross {α x y : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hx : α*x ∈ Set.Ioo (0 : ℝ) 1) (hy : α*y ∈ Set.Ioo (0 : ℝ) 1) :
    (coin (α*x)).expect (fun b => (coin (α*y)).weight b / (coin α).weight b) =
      1 + α/(1-α) * ((x-1)*(y-1)) := by
  rw [coin_mean ⟨hx.1.le,hx.2.le⟩]
  simp only [coin,clip_eq hy.1.le hy.2.le,clip_eq ha.1.le ha.2.le, Bool.false_eq_true,↓reduceIte]
  have h₁ := ha.1
  have h₂ := sub_pos.mpr ha.2
  field_simp
  ring

theorem trial_cross {I : Type*} [Fintype I] [DecidableEq I] {v w : I → ℝ} {α : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hv : Valid v α) (hw : Valid w α) :
    (trial v α).expect (fun g => (trial w α).weight g / nullMass I α g) ≤
      Real.exp (α/(1-α) * ∑ i, (v i-1)*(w i-1)) := by
  let f := fun i (b : Bool) => (coin (α*w i)).weight b / (coin α).weight b
  have he (g : Obs I) : (trial w α).weight g / nullMass I α g = ∏ i, f i (g i) := by
    simp only [trial, nullMass, pi, f, mul_one, Finset.prod_div_distrib]
  simp only [he]
  rw [trial, expect_pi_product _ f, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact expect_nonneg _ fun b => div_nonneg (nonneg _ _) (nonneg _ _)
  intro i _
  unfold f
  rw [coin_cross ha (hv i) (hw i), add_comm]
  exact Real.add_one_le_exp _

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n] {t : ℝ}

def ratio (t : ℝ) (x : Labels n L) (g : Graph n) :=
  (S.model.channel t x).weight g / nullMass (Edge n) (t/n) g

omit [NeZero n] in
theorem ratio_nonneg (t : ℝ) (x : Labels n L) (g : Graph n) : 0 ≤ S.ratio t x g :=
  div_nonneg (nonneg _ _) ((trial _ _).nonneg g)

omit [Nontrivial L] in
theorem overlap_formula (x y : Labels n L) :
    (n : ℝ)^2 * overlap (uniform (Fin n)) x y =
      2 * (∑ e : Edge n, C (x e.val.1) (x e.val.2) * C (y e.val.1) (y e.val.2)) +
        (n : ℝ)*(qreal L - 1)^2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let f := fun i j => C (x i) (x j) * C (y i) (y j)
  have hs (i j) : f i j = f j i := by simp [f,C,eq_comm]
  unfold overlap
  simp only [expect_uniform,Fintype.card_fin,← Finset.sum_div]
  rw [edge_sum _ hs]
  simp only [f, C_same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem weighted_overlap (x y : Labels n L) :
    (∑ i, (S.model.weights n x i - 1) * (S.model.weights n y i - 1)) ≤
      S.r^2 * ((n : ℝ)^2 * ((qreal L - 1) * gain (uniform (Fin n)) x y)) / 2 := by
  let f := fun e : Edge n => C (x e.val.1) (x e.val.2) * C (y e.val.1) (y e.val.2)
  have he (i : Edge n) :
      (S.model.weights n x i - 1) * (S.model.weights n y i - 1) = S.r^2 * f i := by
    simp only [Model.weights, model, assort,W,f]; ring
  simp only [he,← Finset.mul_sum]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (overlap_le_gain (uniform (Fin n)) x y) (sq_nonneg (n : ℝ))
  rw [overlap_formula] at h
  unfold f
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (qreal L-1))]

def crossConst (t : ℝ) := t*S.r^2*(qreal L-1)*qreal L

omit [DecidableEq L] in
theorem cross_pos (ht : 0 < t) : 0 < S.crossConst t := by
  unfold crossConst
  exact mul_pos (mul_pos (mul_pos ht (pow_pos S.hr.1 2)) (qlarge L)) (qpos L)

theorem cross_bound (ht : 0 < t) (s : Small (t/n) S.upper) (x y : Labels n L)
    {δ : ℝ} (hb : accuracy (uniform (Fin n)) x y < 1/qreal L + δ) :
    (S.model.channel t x).expect (S.ratio t y) ≤ Real.exp (n * (S.crossConst t * δ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : gain (uniform (Fin n)) x y < qreal L * δ := by
    have h := mul_lt_mul_of_pos_left hb (qpos L)
    rw [mul_add,mul_div_cancel₀ _ (qpos L).ne'] at h
    rw [gain_eq]
    linarith
  have ha : t/n/(1-t/n) ≤ 2*(t/n) := by
    rw [div_le_iff₀ (sub_pos.mpr s.domain.2)]
    nlinarith [s.pos,s.half]
  have hv := valid s (S.bounded n)
  unfold ratio
  rw [Model.channel_eq]
  apply (trial_cross s.domain (hv x) (hv y)).trans
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (S.weighted_overlap x y)
    (div_nonneg s.pos.le (sub_pos.mpr s.domain.2).le)).trans
  calc
    _ ≤ 2*(t/n) * (S.r^2 * ((n : ℝ)^2 * ((qreal L - 1) * (qreal L*δ))) / 2) := by
      have := gain_nonneg (uniform (Fin n)) x y
      have := qlarge L
      gcongr
    _ = _ := by unfold crossConst; field_simp

end Sym
end Astra

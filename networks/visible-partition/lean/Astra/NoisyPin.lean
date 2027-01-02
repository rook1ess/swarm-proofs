module

public import Astra.ProbeBound

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Direction

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
  {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L))

def readAt (i : Fin n) (x : Labels n L) : FiniteLaw L where
  weight a := (1-S.r)*(uniform L).weight a + S.r * (deterministic (fun z => z i) x).weight a
  nonneg a := add_nonneg (mul_nonneg S.lower_pos.le (nonneg _ _))
    (mul_nonneg S.hr.1.le (nonneg _ _))
  total := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,total,total]; ring

omit [NeZero n] in
theorem read_expect (i : Fin n) (x : Labels n L) (f : L → ℝ) :
    (S.readAt i x).expect f = (1-S.r)*(uniform L).expect f + S.r*f (x i) := by
  unfold expect readAt
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [← deterministic_expect (fun z => z i) x f]
  rfl

theorem read_joint (x : Labels n L) (j : Fin n) (a : L) :
    ((noisy S n).send x).weight (j,a) = (uniform (Fin n)).weight j * (S.readAt j x).weight a := by
  change ((uniform (Fin n)).weight j * (uniform L).weight a) * (noisy S n).lr x (j,a) = _
  rw [noisy_lr]
  simp only [readAt,W,C,deterministic,uniform,qreal]
  have hp := qpos L; unfold qreal at hp
  split <;> field_simp <;> ring

theorem read_output (j : Fin n) (a : L) :
    (p.output (noisy S n).send).weight (j,a) =
      (uniform (Fin n)).weight j * (p.output (S.readAt j)).weight a := by
  simp only [output,read_joint,expect_mul_left]

theorem read_posterior (j : Fin n) (a : L) :
    p.posterior (noisy S n).send (j,a) = p.posterior (S.readAt j) a := by
  have hn : 0 < (uniform (Fin n)).weight j := by exact inv_pos.mpr (qpos (Fin n))
  apply ext_weight
  intro x
  simp only [posterior,read_output,read_joint,mul_eq_zero,hn.ne',false_or]
  split
  · rfl
  · field_simp

theorem read_mean (F : FiniteLaw (Labels n L) → ℝ) :
    p.after (noisy S n).send F = (uniform (Fin n)).expect (fun j => p.after (S.readAt j) F) := by
  simp only [after,expect,Fintype.sum_prod_type,read_output,read_posterior,
    Finset.mul_sum,mul_assoc]

omit [NeZero n] in
theorem read_diff (j : Fin n) (g : Labels n L → L → ℝ) :
    (p.output (S.readAt j)).expect (fun y =>
      (p.posterior (S.readAt j) y).expect (fun x => g x y) - p.expect (fun x => g x y)) =
      S.r * (p.expect (fun x => g x (x j)) - p.expect (fun z => p.expect (fun x => g x (z j)))) := by
  rw [expect_sub,disintegrate,output_expect]
  simp only [read_expect,expect_add,expect_mul_left,expect_const]
  rw [p.swap_expect (uniform L) g]
  ring

omit [NeZero n] in
theorem read_pair (i j : Fin n) :
    S.r^2 * (S.model.pairScore p i j - Λ (S.model.proxy p i j))^2 ≤
      S.width^2 * (p.after (S.readAt j) (fun r => S.model.tests r i) - S.model.tests p i) := by
  have h := p.sum_sq_control (S.readAt j) (fun b x => S.model.kernel (x i) b) id
  simp only [id_eq] at h
  rw [S.read_diff p j (fun x a => S.model.kernel (x i) a),mul_pow] at h
  have hl := S.lower_pos
  have hu := S.upper_ge
  have hpx := p.expect_interval (fun x => S.model_limits (x i) (x j))
  have hpy := p.expect_interval (fun z => p.expect_interval (fun x => S.model_limits (x i) (z j)))
  have he := Λ_lip (hl.trans_le hpx.1) (hl.trans_le hpy.1)
    (S.log_bound ⟨by linarith [hpx.1],by linarith [hpx.2]⟩)
    (S.log_bound ⟨by linarith [hpy.1],by linarith [hpy.2]⟩)
  have hs := sq_le_sq.mpr (he.trans (le_abs_self _))
  rw [mul_pow,sq_abs] at hs
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg S.r)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem read_control :
    S.r^2 * (S.model.jointEnergy p - S.model.productEnergy p)^2 ≤
      S.width^2 / 4 * (p.after (noisy S n).send S.model.monitor - S.model.monitor p) := by
  let u := uniform (Fin n)
  let f := fun i j => S.model.pairScore p i j - Λ (S.model.proxy p i j)
  have hs : S.model.jointEnergy p - S.model.productEnergy p = u.expect (fun j =>
      u.expect (fun i => f i j))/2 := by
    rw [Model.jointEnergy,Model.productEnergy,← sub_div,← expect_sub]
    simpa only [f,expect_sub,u] using congrArg (fun y : ℝ => y/2) (u.swap_expect u f)
  rw [hs,div_pow,show (2:ℝ)^2 = 4 by norm_num,div_mul_eq_mul_div,← mul_div_assoc,read_mean]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (u.sq_expect_le_expect_sq _) (sq_nonneg _)).trans ?_) (by norm_num)
  rw [← u.expect_const (S.model.monitor p),← expect_sub,← expect_mul_left,← expect_mul_left]
  apply expect_mono
  intro j
  apply (mul_le_mul_of_nonneg_left (u.sq_expect_le_expect_sq _) (sq_nonneg S.r)).trans
  unfold after Model.monitor
  rw [swap_expect _ _ (fun y i => S.model.tests _ i),← expect_sub,← expect_mul_left,← expect_mul_left]
  exact u.expect_mono fun i => S.read_pair p i j

end Astra.Sym

module

public import Astra.RelativeTrial

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary Signal
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L]
    (S : Sym L) {n : ℕ} [NeZero n] {t : ℝ} (s : Small (t/n) S.upper)
    (p : FiniteLaw (Labels n L)) (a : L)

/-- Input from each old vertex to a proposed root of fixed label a. -/
def starWeights (a : L) (x : Labels n L) (j : Fin n) := S.model.kernel (x j) a
def starMeans (j : Fin n) := p.expect (fun x => S.starWeights a x j)

omit [NeZero n] in
theorem star_bounded : Bounded (S.starWeights (n := n) a) S.upper :=
  fun x j => ⟨S.model.positive (x j) a,(S.model_limits _ _).2⟩

omit [NeZero n] in
theorem mean_bounds (j : Fin n) : S.starMeans p a j ∈ Set.Icc S.lower S.upper :=
  p.expect_interval fun _ => S.model_limits _ _

omit [NeZero n] in
include s in
theorem mean_valid : Valid (S.starMeans p a) (t/n) := by
  intro j
  have hh := S.mean_bounds p a j
  exact ⟨mul_pos s.pos (S.lower_pos.trans_le hh.1),
    (s.bound hh.2).trans_lt (by norm_num)⟩

def childRead := relativeTrial s (S.star_bounded a) (S.mean_valid s p a)

def starCoef (t : ℝ) (z : Fin n × L) : ℝ :=
  if z.2 = a then t*qreal L/(S.starMeans p a z.1*(1-t/n*S.starMeans p a z.1)) else 0

def maxCoef (t : ℝ) := 2*t*qreal L/S.lower

include s in
theorem coef_bounds (z : Fin n × L) : S.starCoef p a t z ∈ Set.Icc 0 (S.maxCoef t) := by
  have hl := S.lower_pos
  have hq := qpos L
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht := (div_pos_iff_of_pos_right hn).mp s.pos
  have hx := S.mean_bounds p a z.1
  have hh : S.lower/2 ≤ S.starMeans p a z.1*(1-t/n*S.starMeans p a z.1) := by
    have hd : 1/2 ≤ 1-t/n*S.starMeans p a z.1 := by linarith [s.bound hx.2]
    nlinarith only [mul_le_mul hx.1 hd (by norm_num) (hl.trans_le hx.1).le]
  unfold starCoef maxCoef
  split
  · refine ⟨div_nonneg (by positivity) ((by positivity : 0 ≤ S.lower/2).trans hh),?_⟩
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans_eq
    ring
  · exact ⟨le_rfl,by positivity⟩

theorem star_pair (x u : Labels n L) (t : ℝ) :
    (Direction.noisy S n).weightedPair p (S.starCoef p a t) x u =
      ∑ j, starTerm (t/n) (S.starMeans p a j) (S.starWeights a x j) (S.starWeights a u j) := by
  let N := Direction.noisy S n
  have he (z : Labels n L) (i : Fin n) :
      N.centered p (i,a) z = S.starWeights a z i - S.starMeans p a i := by
    simp only [N,centered,mix,Direction.noisy_lr]; rfl
  change ((uniform (Fin n)).bind fun _ => uniform L).expect
    (fun z => S.starCoef p a t z*(N.centered p z x*N.centered p z u)) = _
  rw [expect_bind]
  simp only [expect_uniform,starCoef,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,he,Fintype.card_fin,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hq := (qpos L).ne'
  change (_ / qreal L)/n = _
  unfold starTerm
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem child_overlap :
    (Direction.noisy S n).OverlapCap (S.childRead s p a) p (S.maxCoef t) := by
  refine ⟨S.starCoef p a t,S.coef_bounds s p a,fun x u => ?_⟩
  rw [star_pair]
  exact relative_overlap s _ _ _ _

theorem child_moment :
    (S.childRead s p a).chi p+(Direction.noisy S n).displacement (S.childRead s p a) p ≤
    momentCost (S.maxCoef t) S.upper*(Direction.noisy S n).corr p :=
  overlap_moment _ _ _ S.noisy_bound (S.child_overlap s p a)

end Astra.Sym

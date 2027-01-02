module

public import Astra.FiniteBounds

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Equiv

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n]

def G (n : ℕ) [NeZero n] (t : ℝ) :=
  optimalGain (uniform (Fin n)) (S.model.iid n) (S.model.channel t)

def prob (t δ : ℝ) (f : Estimator n L) :=
  success (uniform (Fin n)) (S.model.iid n) (S.model.channel t) δ f

def best (n : ℕ) [NeZero n] (t δ : ℝ) :=
  decision (S.model.iid n) (S.model.channel t) (win (uniform (Fin n)) δ)

def opt (n : ℕ) [NeZero n] (t δ : ℝ) := S.prob t δ (S.best n t δ)

def expected (t : ℝ) (f : Estimator n L) :=
  payoff (S.model.iid n) (S.model.channel t) (accuracy (uniform (Fin n))) f

def maximize (n : ℕ) [NeZero n] (t : ℝ) :=
  decision (S.model.iid n) (S.model.channel t) (gain (uniform (Fin n)))

theorem prob_le (t δ : ℝ) (f : Estimator n L) : S.prob t δ f ≤ S.opt n t δ :=
  success_le _ _ _ _ _

theorem expected_bounds (t : ℝ) (f : Estimator n L) :
    1/qreal L ≤ S.expected t f ∧ qreal L*S.expected t f - 1 ≤ S.G n t := by
  have h := payoff_le (S.model.iid n) (S.model.channel t) (gain (uniform (Fin n))) f
  change _ ≤ S.G n t at h
  simp only [payoff,gain_eq,expect_sub,expect_mul_left,expect_const] at h
  refine ⟨?_,h⟩
  have hl := (S.model.iid n).expect_mono fun x => (S.model.channel t x).expect_mono
    fun g => accuracy_min (uniform (Fin n)) x (f g)
  simpa only [expect_const, expected, payoff] using hl

theorem expected_max (n : ℕ) [NeZero n] (t : ℝ) :
    qreal L*S.expected t (S.maximize n t) - 1 = S.G n t := by
  unfold G optimalGain optimum expected maximize payoff
  simp only [gain_eq, expect_sub, expect_mul_left, expect_const]

theorem gain_energy (n : ℕ) [NeZero n] (t : ℝ) :
    S.E n t ≤ (qreal L-1)*S.G n t ∧ S.G n t^4 ≤ lossFactor L*S.E n t :=
  ⟨energy_le_optimal _ _ _,optimal_bound _ _ _⟩

theorem win_energy (n : ℕ) [NeZero n] (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    qreal L*δ*S.opt n t δ ≤ S.G n t ∧ S.G n t ≤ qreal L*δ+qreal L*S.opt n t δ :=
  ⟨success_bound _ _ _ _,gain_success _ _ _ hδ⟩

theorem prob_eq (t δ : ℝ) (f : Estimator n L) :
    S.prob t δ f = (S.model.joint n t).expect (fun z =>
      win (uniform (Fin n)) δ z.1 (f z.2)) := by
  rw [Model.joint, expect_bind]
  rfl

theorem prob_unit (t δ : ℝ) (f : Estimator n L) : S.prob t δ f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [prob_eq]
  constructor
  · apply expect_nonneg; intro z; unfold win; split <;> norm_num
  · apply le_trans _ ((S.model.joint n t).expect_const 1).le
    apply expect_mono; intro z; unfold win; split <;> norm_num

theorem opt_unit (n : ℕ) [NeZero n] (t δ : ℝ) : S.opt n t δ ∈ Set.Icc (0 : ℝ) 1 :=
  S.prob_unit _ _ _

theorem control_opt {t u A : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hnt : S.regular n t) (hnu : S.regular n u) (hA : (n : ℝ)*(u-t)^2 ≤ A) (δ : ℝ) :
    S.opt n u δ ^ 2 ≤ Real.exp (2*A*S.upper/t) * S.opt n t δ ∧
    (1-S.opt n u δ)^2 ≤ Real.exp (2*A*S.upper/t) * (1-S.opt n t δ) := by
  have hh : 0 < S.upper := by linarith [S.upper_ge]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk (a b : L) : S.model.kernel a b ≤ S.upper :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (C_max a b) S.hr.1.le)
  have hs : u*S.upper ≤ n := by
    unfold regular at hnu
    linarith [mul_pos hu hh]
  have hc := S.model.local_controls hp ht hu.le hk hnt hs hA
  let U := fun (f : Estimator n L) (z : Labels n L × Graph n) =>
    win (uniform (Fin n)) δ z.1 (f z.2)
  have hev (f : Estimator n L) (z) : U f z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold U win
    split <;> simp
  constructor
  · have h := hc _ (hev (S.best n u δ))
    rw [show S.opt n u δ = (S.model.joint n u).expect (U (S.best n u δ)) from S.prob_eq u δ _]
    apply h.trans
    have h' := S.prob_le t δ (S.best n u δ)
    rw [prob_eq] at h'
    exact mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
  · let f := S.best n t δ
    have h := hc (fun z => 1 - U f z) fun z =>
      ⟨sub_nonneg.mpr (hev f z).2, sub_le_self _ (hev f z).1⟩
    rw [expect_sub, expect_const, expect_sub, expect_const] at h
    have h' := S.prob_le u δ f
    rw [prob_eq] at h'
    rw [show S.opt n t δ = (S.model.joint n t).expect (U f) from S.prob_eq t δ f]
    apply le_trans _ h
    exact pow_le_pow_left₀ (sub_nonneg.mpr (S.opt_unit n u δ).2)
      (sub_le_sub_left h' 1) 2

theorem loss_pos (L : Type*) [Fintype L] [DecidableEq L] [Nontrivial L] :
    0 < lossFactor L := by
  unfold lossFactor
  have := qpos L
  have := qpos (Perm L)
  have := qlarge L
  positivity

def required (L : Type*) [Fintype L] [DecidableEq L] (δ : ℝ) :=
  (qreal L*δ/2)^4 / lossFactor L

theorem required_pos {δ : ℝ} (hδ : 0 < δ) : 0 < required L δ :=
  div_pos (by have := qpos L; positivity) (loss_pos L)

theorem half_implies {t δ : ℝ} (hδ : 0 < δ) (hs : 1/2 ≤ S.opt n t δ) :
    required L δ ≤ S.E n t := by
  have h := (S.win_energy n t hδ.le).1
  have hh : qreal L*δ/2 ≤ S.G n t := by
    linarith [mul_le_mul_of_nonneg_left hs (mul_pos (qpos L) hδ).le]
  unfold required
  rw [div_le_iff₀ (loss_pos L), mul_comm (S.E _ _)]
  exact (pow_le_pow_left₀ (by have := qpos L; positivity) hh 4).trans (S.gain_energy n t).2

theorem prob_of_energy {t δ e : ℝ} (he : e ≤ S.E n t) (hδ : 0 ≤ δ)
    (hb : δ ≤ e / (2*(qreal L-1)*qreal L)) :
    e / (2*(qreal L-1)*qreal L) ≤ S.opt n t δ := by
  have hh : 0 < 2*(qreal L-1)*qreal L := by have := qlarge L; have := qpos L; positivity
  rw [le_div_iff₀ hh] at hb
  rw [div_le_iff₀ hh]
  have ht := (S.gain_energy n t).1
  have hg := mul_le_mul_of_nonneg_left (S.win_energy n t hδ).2 (qlarge L).le
  linarith

end Astra.Sym

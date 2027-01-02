module

public import Astra.Cross

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n] {t δ c : ℝ}

def bad (δ : ℝ) (x y : Labels n L) := 1 - win (uniform (Fin n)) δ x y

omit [Nontrivial L] in
theorem bad_unit (δ : ℝ) (x y : Labels n L) : bad δ x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bad win
  split <;> simp

def rawBad (t δ : ℝ) (x : Labels n L) (g : Graph n) :=
  (S.model.iid n).expect (fun y => bad δ x y * S.ratio t y g)

def postBad (t δ : ℝ) (x : Labels n L) (g : Graph n) :=
  (S.model.post t g).expect (bad δ x)

theorem postBad_unit (t δ : ℝ) (x : Labels n L) (g : Graph n) :
    S.postBad t δ x g ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expect_nonneg _ fun y => (bad_unit δ x y).1,
    ((S.model.post t g).expect_mono fun y => (bad_unit δ x y).2).trans_eq
      ((S.model.post t g).expect_const 1)⟩

theorem postBad_eq (t δ : ℝ) (x : Labels n L) (g : Graph n) :
    S.Z t g * S.postBad t δ x g = S.rawBad t δ x g := by
  unfold Z postBad rawBad ratio Model.law Model.post
  rw [← expect_mul_left]
  simp only [expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he := (S.model.iid n).bayes (S.model.channel t) y g
  calc
    _ = ((S.model.iid n).output (S.model.channel t)).weight g *
        ((S.model.iid n).posterior (S.model.channel t) g).weight y *
        bad δ x y / nullMass (Edge n) (t/n) g := by ring
    _ = _ := by rw [he]; ring

theorem rawBad_bound (ht : 0 < t) (s : Small (t/n) S.upper) (δ : ℝ) :
    (S.model.joint n t).expect (fun z => S.rawBad t δ z.1 z.2) ≤
      Real.exp (n*(S.crossConst t * δ)) := by
  rw [Model.joint, expect_bind]
  apply le_trans _ ((S.model.iid n).expect_const _).le
  apply expect_mono
  intro x
  unfold rawBad
  rw [swap_expect (S.model.channel t x) (S.model.iid n) (fun g y => bad δ x y * S.ratio t y g)]
  apply le_trans _ ((S.model.iid n).expect_const _).le
  apply expect_mono
  intro y
  rw [expect_mul_left]
  unfold bad win
  split
  · rw [sub_self, zero_mul]
    exact (Real.exp_pos _).le
  · rename_i h
    rw [sub_zero,one_mul]
    exact S.cross_bound ht s x y (not_le.mp h)

theorem bad_dominates (t δ : ℝ) :
    1 - S.opt n t δ ≤ (S.model.joint n t).expect (fun z => S.postBad t δ z.1 z.2) := by
  let p := S.model.iid n
  let K := S.model.channel (n := n) t
  let f := win (uniform (Fin n)) (L := L) δ
  let R := p.posterior K
  have hh := random_payoff_le p K f R
  rw [Model.joint, expect_bind]
  change _ ≤ p.expect (fun x => (K x).expect (fun g => (R g).expect (fun y => 1 - f x y)))
  rw [← p.disintegrate K (fun x g => (R g).expect (fun y => 1 - f x y))]
  simp only [expect_sub, expect_const]
  have he (g : Graph n) :
      (p.posterior K g).expect (fun x => (R g).expect (f x)) =
      (R g).expect (fun y => (p.posterior K g).expect (fun x => f x y)) :=
    swap_expect _ _ _
  simp only [he]
  exact sub_le_sub_left hh 1

theorem bad_pointwise (s : Small (t/n) S.upper) (hc : 0 < c) (hD : 3*c ≤ S.D n t)
    (δ : ℝ) (x : Labels n L) (g : Graph n) :
    S.postBad t δ x g ≤ Real.exp (-(2*n*c)) * S.rawBad t δ x g +
      (S.logZ t g - (n : ℝ)*S.D n t)^2 / ((n : ℝ)*c)^2 := by
  have hp := S.Z_pos s g
  have hb := S.postBad_unit t δ x g
  rw [← S.postBad_eq t δ x g]
  by_cases hl : 2*n*c ≤ S.logZ t g
  · have ht : 1 ≤ Real.exp (-(2*n*c)) * S.Z t g := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul]
      exact (Real.le_log_iff_exp_le hp).mp hl
    rw [← mul_assoc]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hb.1 ht)
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    apply hb.2.trans
    apply le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (mul_nonneg hp.le hb.1))
    rw [le_div_iff₀ (by positivity : 0 < ((n : ℝ)*c)^2), one_mul]
    have hh := mul_le_mul_of_nonneg_left hD hn.le
    rw [← neg_sq (S.logZ _ _ - _)]
    exact pow_le_pow_left₀ (mul_pos hn hc).le (by linarith) _

end Astra.Sym

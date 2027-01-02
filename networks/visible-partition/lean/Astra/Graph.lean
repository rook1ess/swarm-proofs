module

public import Astra.Decision
public import Astra.Parameters

@[expose] public section
noncomputable section
namespace Astra

open FiniteLaw

def clip (p : ℝ) : ℝ := max 0 (min p 1)

theorem clip_eq {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : clip p = p := by
  rw [clip, min_eq_left hp', max_eq_right hp]

def coin (p : ℝ) : FiniteLaw Bool where
  weight b := if b then clip p else 1 - clip p
  nonneg b := by
    have h : clip p ≤ 1 := max_le zero_le_one (min_le_right p _)
    cases b
    · exact sub_nonneg.mpr h
    · exact le_max_left _ _
  total := by simp

theorem coin_mean {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (coin p).expect f = p * f true + (1 - p) * f false := by
  simp [coin, expect, clip_eq h.1 h.2]

/-- Each unordered pair occurs once. No diagonal variable or reverse copy. -/
abbrev Edge (n : ℕ) := {z : Fin n × Fin n // z.1 < z.2}
abbrev Graph (n : ℕ) := Edge n → Bool
abbrev Labels (n : ℕ) (L : Type*) := Fin n → L
abbrev Estimator (n : ℕ) (L : Type*) := Graph n → Labels n L

variable {L : Type*} [Fintype L]

structure Model (L : Type*) [Fintype L] where
  prior : FiniteLaw L
  kernel : L → L → ℝ
  positive : ∀ a b, 0 < kernel a b
  symmetric : ∀ a b, kernel a b = kernel b a

namespace Model

variable (M : Model L) {n : ℕ}

def iid (n : ℕ) : FiniteLaw (Labels n L) := pi (fun _ => M.prior)

def rate (t : ℝ) (x : Labels n L) (e : Edge n) :=
  t * M.kernel (x e.val.1) (x e.val.2) / n

def channel (t : ℝ) (x : Labels n L) : FiniteLaw (Graph n) :=
  pi fun e => coin (M.rate t x e)

def joint (n : ℕ) (t : ℝ) := (M.iid n).bind (M.channel t)
def law (n : ℕ) (t : ℝ) := (M.iid n).output (M.channel t)
def post (t : ℝ) (g : Graph n) := (M.iid n).posterior (M.channel t) g

theorem joint_formula (t : ℝ) (x : Labels n L) (g : Graph n)
    (h : ∀ e, M.rate t x e ∈ Set.Icc (0 : ℝ) 1) :
    (M.joint n t).weight (x,g) =
      (∏ i, M.prior.weight (x i)) *
      ∏ e, if g e then M.rate t x e else 1 - M.rate t x e := by
  simp only [joint, FiniteLaw.bind, iid, channel, pi, coin, clip_eq (h _).1 (h _).2]

theorem independent_edges (t : ℝ) (x : Labels n L) (f : Edge n → Bool → ℝ) :
    (M.channel t x).expect (fun g => ∏ e, f e (g e)) =
      ∏ e, (coin (M.rate t x e)).expect (f e) := expect_pi_product _ _

theorem replica (t : ℝ) (n : ℕ) (f : Labels n L → ℝ) :
    (M.law n t).expect (fun g => (M.post t g).expect f) = (M.iid n).expect f :=
  replica_marginal _ _ _

end Model

variable [DecidableEq L] [Nonempty L]

def W (r : ℝ) (a b : L) := 1 + r * C a b

omit [Nonempty L] in
theorem W_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a b : L) : 0 < W r a b := by
  unfold W
  nlinarith [hr.1, hr.2, mul_le_mul_of_nonneg_left (C_min a b) hr.1.le]

def assort (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L]
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Model L where
  prior := uniform L
  kernel := W r
  positive := W_pos hr
  symmetric a b := by simp [W, C, eq_comm]

def Rates.model (R : Rates) (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] : Model L :=
  assort L (R.lam (Fintype.card L)) (R.lam_mem _ Fintype.card_pos)

theorem Rates.rate_eq (R : Rates) {n : ℕ} (x : Labels n L) (e : Edge n) :
    (R.model L).rate (R.degree (Fintype.card L)) x e =
      (if x e.val.1 = x e.val.2 then R.a else R.b) / n := by
  simp only [Model.rate, Rates.model, assort, W, C, qreal]
  split
  · rw [R.same _ Fintype.card_pos]
  · simp only [zero_sub, mul_neg, mul_one, ← sub_eq_add_neg, R.diff _ Fintype.card_pos]

/-- Original iid-uniform SBM mass formula. Clipping is inactive for n ≥ a. -/
theorem Rates.original (R : Rates) {n : ℕ} (hn : R.a ≤ n) (x : Labels n L) (g : Graph n) :
    ((R.model L).joint n (R.degree (Fintype.card L))).weight (x,g) =
      (qreal L)⁻¹ ^ n * ∏ e : Edge n,
        let p := (if x e.val.1 = x e.val.2 then R.a else R.b) / n
        if g e then p else 1 - p := by
  have hn' := lt_of_lt_of_le (R.bpos.trans R.gap) hn
  have h (e : Edge n) : (R.model L).rate (R.degree (Fintype.card L)) x e ∈ Set.Icc (0 : ℝ) 1 := by
    rw [R.rate_eq, Set.mem_Icc, div_le_one hn']
    split
    · exact ⟨div_nonneg (R.bpos.trans R.gap).le hn'.le, hn⟩
    · exact ⟨div_nonneg R.bpos.le hn'.le, R.gap.le.trans hn⟩
  rw [Model.joint_formula _ _ x g h]
  simp only [R.rate_eq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Rates.model, assort, uniform, qreal]

end Astra

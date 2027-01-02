module

public import Astra.Secant
public import Astra.Transfer

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

theorem edge_sum {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * (∑ e : Edge n, f e.val.1 e.val.2) + ∑ i, f i i := by
  let φ := fun i j => if i < j then f i j else 0
  have h1 : (∑ e : Edge n, f e.val.1 e.val.2) = ∑ i, ∑ j, φ i j := by
    let p := fun z : Fin n × Fin n => z.1 < z.2
    let s := Finset.univ.filter p
    rw [← Finset.sum_subtype (p := p) s (by simp [s]) (fun z => f z.1 z.2)]
    unfold s
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h2 : (∑ i, f i i) = ∑ i, ∑ j, if i = j then f i j else 0 := by simp
  have ht (i j) : f i j = φ i j + φ j i + (if i = j then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [φ, h, h.ne, not_lt.mpr h.le]
    · simp [φ, h]
    · simp [φ, h, h.ne', not_lt.mpr h.le, hf i j]
  rw [h1, h2, two_mul]
  conv_rhs => lhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ht i j

variable {L : Type*} [Fintype L]

namespace Model
variable (M : Model L) {n : ℕ}

def weights (n : ℕ) (x : Labels n L) (e : Edge n) := M.kernel (x e.val.1) (x e.val.2)

theorem channel_eq (n : ℕ) (t : ℝ) : M.channel (n := n) t = Binary.kernel (M.weights n) (t/n) := by
  funext x
  unfold channel Binary.kernel trial
  congr 1
  funext e
  rw [rate, weights, div_mul_eq_mul_div]

/-- KL per vertex relative to the null product law. -/
def entropy (n : ℕ) (t : ℝ) := divergence (M.iid n) (M.weights n) (t/n) / n

theorem entropy_formula (n : ℕ) (t : ℝ)
    (hq : ∀ g, 0 < nullMass (Edge n) (t/n) g) :
    M.entropy n t =
      (M.law n t).expect (fun g => Real.log ((M.law n t).weight g /
        nullMass (Edge n) (t/n) g)) / n := by
  have hp : mass (M.iid n) (M.weights n) (t/n) = (M.law n t).weight := by
    rw [law, channel_eq]; rfl
  let p := M.law n t
  let q := trial (fun _ : Edge n => 1) (t/n)
  unfold entropy divergence kl perspective
  rw [hp]
  have he (g : Graph n) : q.weight g * Λ (p.weight g / q.weight g) =
      p.weight g * Real.log (p.weight g / q.weight g) - p.weight g + q.weight g := by
    have hh : 0 < q.weight g := hq g
    unfold Λ
    field_simp
  change (∑ g, q.weight g * Λ (p.weight g / q.weight g)) / n = _
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, p.total, q.total, sub_add_cancel]
  rfl

end Model

structure Sym (L : Type*) [Fintype L] where
  r : ℝ
  hr : r ∈ Set.Ioo (0 : ℝ) 1

namespace Sym
variable [DecidableEq L] [Nontrivial L] (S : Sym L)

def model := assort L S.r S.hr

def upper := 1 + S.r * (qreal L - 1)

omit [DecidableEq L] in
theorem upper_ge : 1 ≤ S.upper := by
  unfold upper
  linarith [mul_pos S.hr.1 (qlarge L)]

theorem bounded (n : ℕ) : Bounded (S.model.weights n) S.upper := by
  intro x e
  exact ⟨W_pos S.hr _ _, add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (C_max _ _) S.hr.1.le)⟩

def E (n : ℕ) [NeZero n] (t : ℝ) :=
  informationEnergy (uniform (Fin n)) (S.model.iid n) (S.model.channel t)

def P (n : ℕ) (t : ℝ) :=
  power (S.model.iid n) (S.model.weights n) (t/n)

theorem edge_projection {n : ℕ} (t : ℝ) (e : Edge n) :
    edgePower (S.model.iid n) (S.model.weights n) (t/n) e =
      (S.model.law n t).expect (fun g =>
        S.r ^ 2 * pair (S.model.post t g) e.val.1 e.val.2 ^ 2) := by
  rw [Model.law]
  unfold Model.post
  rw [Model.channel_eq]
  unfold edgePower predictionPower obsLaw
  apply expect_congr
  intro g
  rw [← mul_pow]
  congr 1
  rw [pair, ← expect_mul_left]
  apply expect_congr
  intro x
  change 1 + S.r * C (x e.val.1) (x e.val.2) - 1 = _
  ring

omit [Nontrivial L] in
theorem conditional_sum {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L)) :
    (n : ℝ)^2 * energy (uniform (Fin n)) p =
      2 * (∑ e : Edge n, pair p e.val.1 e.val.2 ^ 2) + (n : ℝ)*(qreal L - 1)^2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hd (i : Fin n) : pair p i i = qreal L - 1 := by simp [pair, C_same]
  have hs (i j : Fin n) : pair p i j ^ 2 = pair p j i ^ 2 := by
    have ht : pair p i j = pair p j i := by
      apply expect_congr
      intro x
      simp [C, eq_comm]
    rw [ht]
  rw [energy]
  simp only [expect_uniform, Fintype.card_fin, ← Finset.sum_div]
  rw [edge_sum _ hs]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Exact diagonal correction for the simple graph. -/
theorem projection (n : ℕ) [NeZero n] (t : ℝ) :
    S.r^2 * ((n : ℝ)^2 * S.E n t) =
      2 * S.P n t + S.r^2 * ((n : ℝ)*(qreal L-1)^2) := by
  let p := S.model.law n t
  let a := fun (g : Graph n) (e : Edge n) => pair (S.model.post t g) e.val.1 e.val.2 ^ 2
  have he : (n : ℝ)^2 * S.E n t =
      2 * p.expect (fun g => ∑ e, a g e) + (n : ℝ)*(qreal L-1)^2 := by
    unfold E informationEnergy
    rw [← expect_mul_left]
    have ht := p.expect_congr fun g => conditional_sum (S.model.post t g)
    simp only [expect_add, expect_mul_left, expect_const] at ht
    rw [expect_mul_left]
    exact ht
  have hm : S.P n t = S.r^2 * p.expect (fun g => ∑ e, a g e) := by
    unfold P power
    simp only [edge_projection, expect_mul_left, ← Finset.mul_sum]
    rw [expect_fintype_sum p (fun e g => a g e)]
  rw [he, hm]
  ring

end Sym
end Astra

module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Astra.Experiment
public import Astra.Transfer

/-!
# Networks as simple graphs

The proofs describe a network on `n` vertices by a Boolean function on the pairs `i < j` and join a
pair with probability `t * B a b / n`. The statements use `SimpleGraph` and `t * B a b / (n - 1)`.
This file contains the translation that is common to both statements. The change of the edge
probability moves the density from `t` to `t * n / (n - 1)`. This is a distance of order `1 / n`,
and the laws of a network at two densities with a distance of order `1 / √n` control each other.
-/

@[expose] public section
noncomputable section
namespace VisiblePartition
open Finset Filter Topology
open scoped Classical
open Astra (FiniteLaw Edge clip coin Controls)

/-! ### Networks -/

/-- A simple graph as a function on the pairs `i < j`. -/
def enc (n : ℕ) : SimpleGraph (Fin n) ≃ Astra.Graph n where
  toFun G e := decide (G.Adj e.val.1 e.val.2)
  invFun g := SimpleGraph.fromRel fun i j => ∃ h : i < j, g ⟨(i, j), h⟩ = true
  left_inv G := by
    ext i j
    simp only [SimpleGraph.fromRel_adj, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases lt_or_gt_of_ne h.ne with hij | hij
      · exact Or.inl ⟨hij, h⟩
      · exact Or.inr ⟨hij, h.symm⟩
  right_inv g := by
    funext e
    obtain ⟨⟨i, j⟩, h⟩ := e
    apply Bool.eq_iff_iff.mpr
    simp only [SimpleGraph.fromRel_adj, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨_, h'⟩ | ⟨h', _⟩⟩
      · exact h'
      · exact absurd h' (not_lt.mpr (le_of_lt h))
    · intro h'
      exact ⟨ne_of_lt h, Or.inl ⟨h, h'⟩⟩

theorem prod_pairs {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∏ i, ∏ j ∈ Ioi i, f i j = ∏ e : Edge n, f e.val.1 e.val.2 := by
  rw [← Finset.prod_subtype (p := fun z : Fin n × Fin n => z.1 < z.2)
    (univ.filter fun z => z.1 < z.2) (by simp) (fun z => f z.1 z.2), Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp

theorem factor_eq {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge n) {p q : ℝ} (h : p = clip q) :
    (if G.Adj e.val.1 e.val.2 then p else 1 - p) = (coin q).weight (enc n G e) := by
  subst h
  by_cases hA : G.Adj e.val.1 e.val.2
  · have he : enc n G e = true := by simp [enc, hA]
    rw [ite_eq_left hA, he]
    simp [coin]
  · have he : enc n G e = false := by simp [enc, hA]
    rw [ite_eq_right hA, he]
    simp [coin]

theorem sum_graphs {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G, f G = ∑ g : Astra.Graph n, f ((enc n).symm g) :=
  ((enc n).symm.sum_comp f).symm

/-- The density at which the edge probabilities of the proof are those of the statement. -/
def shift (n : ℕ) (t : ℝ) : ℝ := t * n / (n - 1)

section shift
variable {n : ℕ} {t : ℝ}

theorem size_pos (hn : 2 ≤ n) : (1 : ℝ) ≤ n - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem shift_sub (hn : 2 ≤ n) (t : ℝ) : shift n t - t = t / (n - 1) := by
  have h := size_pos hn
  have h' : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold shift
  field_simp
  ring

theorem shift_ge (hn : 2 ≤ n) (ht : 0 ≤ t) : t ≤ shift n t := by
  have h := shift_sub hn t
  have h' : 0 ≤ t / ((n : ℝ) - 1) := div_nonneg ht (by linarith [size_pos hn])
  linarith

theorem shift_le (hn : 2 ≤ n) (ht : 0 ≤ t) : shift n t ≤ 2 * t := by
  have h := shift_sub hn t
  have h' : t / ((n : ℝ) - 1) ≤ t := div_le_self ht (size_pos hn)
  linarith

theorem shift_near (hn : 2 ≤ n) (t : ℝ) : (n : ℝ) * (shift n t - t) ^ 2 ≤ 2 * t ^ 2 := by
  have h := size_pos hn
  have hp : 0 < ((n : ℝ) - 1) ^ 2 := by positivity
  rw [shift_sub hn, div_pow, ← mul_div_assoc, div_le_iff₀ hp]
  have h2 : (2 : ℝ) ≤ n := by linarith
  nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n - 1)
    (by linarith : (0 : ℝ) ≤ n - 2))]

theorem shift_step (hn : 2 ≤ n) (ht : 0 ≤ t) : shift n t - t ≤ 2 * t / √n := by
  have h := size_pos hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hp
  rw [shift_sub hn, div_le_div_iff₀ (by linarith) hs]
  have h1 : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  nlinarith

theorem tendsto_shift (t : ℝ) : Tendsto (fun n : ℕ => shift n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).const_div_atTop t
  have h' := h.const_add t
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  linarith [shift_sub hn t]

end shift

theorem clip_shift {n : ℕ} {t w : ℝ} (hn : 2 ≤ n) (h : 0 ≤ t * w) :
    min 1 (t * w / ((n : ℝ) - 1)) = clip (shift n t * w / n) := by
  have h1 := size_pos hn
  have h2 : (n : ℝ) ≠ 0 := by linarith
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e : shift n t * w / n = t * w / (n - 1) := by
    unfold shift
    field_simp
  rw [e, clip, min_comm, max_eq_right]
  exact le_min (div_nonneg h (by linarith)) zero_le_one

/-- The null model of the statements is the null model of the proofs at the shifted density. -/
theorem null_mass {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ t) (G : SimpleGraph (Fin n)) :
    (∏ i, ∏ j ∈ Ioi i, if G.Adj i j then min 1 (t / ((n : ℝ) - 1))
      else 1 - min 1 (t / ((n : ℝ) - 1))) =
      Astra.Binary.nullMass (Edge n) (shift n t / n) (enc n G) := by
  have e : min 1 (t / ((n : ℝ) - 1)) = clip (shift n t / n * 1) := by
    have h := clip_shift (t := t) (w := 1) hn (by linarith)
    rw [mul_one, mul_one] at h
    rw [h, mul_one]
  rw [prod_pairs fun i j =>
    if G.Adj i j then min 1 (t / ((n : ℝ) - 1)) else 1 - min 1 (t / ((n : ℝ) - 1))]
  exact Finset.prod_congr rfl fun f _ => factor_eq G f e

theorem shift_unit {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 0 < t) (hn' : t < n - 1) :
    shift n t / n ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := size_pos hn
  have h2 : (n : ℝ) ≠ 0 := by linarith
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e : shift n t / n = t / (n - 1) := by
    unfold shift
    field_simp
  rw [e]
  exact ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr hn'⟩

/-! ### Two nearby densities -/

theorem kernel_bound {L : Type*} [Fintype L] (N : Astra.Model L) :
    ∃ b : ℝ, 0 < b ∧ ∀ a c, N.kernel a c ≤ b := by
  obtain ⟨x, hx⟩ := (Set.finite_range fun z : L × L => N.kernel z.1 z.2).bddAbove
  exact ⟨max 1 x, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a c =>
    (hx ⟨(a, c), rfl⟩).trans (le_max_right _ _)⟩

/-- The laws at the densities `t` and `t * n / (n - 1)` control each other. -/
theorem near_controls {L : Type*} [Fintype L] (N : Astra.Model L) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Controls (N.joint n t) (N.joint n (shift n t)) C ∧
      Controls (N.joint n (shift n t)) (N.joint n t) C := by
  obtain ⟨b, hb, hu⟩ := kernel_bound N
  refine ⟨Real.exp (2 * (2 * t ^ 2) * b / t), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * t * b))] with n hn h1
  have hp : 0 < (n : ℝ) := by linarith [size_pos hn]
  have h₁ := shift_ge hn ht.le
  have h₂ := shift_le hn ht.le
  have hs : 0 < shift n t := ht.trans_le h₁
  have hA := shift_near hn t
  have hb' : shift n t * b ≤ 2 * t * b := mul_le_mul_of_nonneg_right h₂ hb.le
  have htb : 0 < t * b := mul_pos ht hb
  refine ⟨N.local_controls hp ht hs.le hu (by linarith) (by linarith) hA, fun f hf => ?_⟩
  have hA' : (n : ℝ) * (t - shift n t) ^ 2 ≤ 2 * t ^ 2 := by
    rw [← neg_sub, neg_sq]
    exact hA
  refine (N.local_controls hp hs ht.le hu (by linarith) (by linarith) hA' f hf).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (FiniteLaw.expect_nonneg _ fun x => (hf x).1)
  exact div_le_div_of_nonneg_left (by positivity) ht h₁

theorem mean_transfer {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P Q : ∀ n, FiniteLaw (Ω n)} {B C : ℝ}
    {X : ∀ n, Ω n → ℝ} (hB : 0 < B) (hX : ∀ n z, 0 ≤ X n z ∧ X n z ≤ B)
    (h : ∀ᶠ n in atTop, Controls (P n) (Q n) C)
    (hx : Tendsto (fun n => (P n).expect (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => (Q n).expect (X n)) atTop (𝓝 0) := by
  have hh := (((hx.div_const B).const_mul C).sqrt).const_mul B
  rw [zero_div, mul_zero, Real.sqrt_zero, mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n =>
    FiniteLaw.expect_nonneg _ fun z => (hX n z).1) ?_ hh
  filter_upwards [h] with n hn
  have he := hn (fun z => X n z / B) fun z =>
    ⟨div_nonneg (hX n z).1 hB.le, (div_le_one hB).mpr (hX n z).2⟩
  rw [FiniteLaw.expect_div, FiniteLaw.expect_div] at he
  have h' := Real.le_sqrt_of_sq_le he
  rwa [div_le_iff₀' hB] at h'

/-- A sequence of optimal probabilities that stays away from `0` and `1` at one density does so at
the other density. -/
theorem gap_transfer {u v : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ n in atTop, u n ^ 2 ≤ C * v n ∧ (1 - u n) ^ 2 ≤ C * (1 - v n))
    (h₁ : 0 < liminf u atTop) (h₂ : limsup u atTop < 1) :
    0 < liminf v atTop ∧ limsup v atTop < 1 := by
  constructor
  · obtain ⟨b, hb, hb'⟩ := exists_between h₁
    have hl := eventually_lt_of_lt_liminf hb' (isBoundedUnder_of ⟨0, fun n => (hu n).1⟩)
    refine (by positivity : 0 < b ^ 2 / C).trans_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun n => (hv n).2) ?_)
    filter_upwards [hl, h] with n hn h
    rw [div_le_iff₀ hC, mul_comm]
    exact (pow_le_pow_left₀ hb.le hn.le 2).trans h.1
  · obtain ⟨b, hb', hb⟩ := exists_between h₂
    have hl := eventually_lt_of_limsup_lt hb' (isBoundedUnder_of ⟨1, fun n => (hu n).2⟩)
    have hp := sub_pos.mpr hb
    refine (limsup_le_of_le (isCoboundedUnder_le_of_le _ fun n => (hv n).1) ?_).trans_lt
      (sub_lt_self 1 (by positivity : 0 < (1 - b) ^ 2 / C))
    filter_upwards [hl, h] with n hn h
    rw [le_sub_comm, div_le_iff₀ hC, mul_comm]
    exact (pow_le_pow_left₀ hp.le (sub_le_sub_left hn.le 1) 2).trans h.2

end VisiblePartition

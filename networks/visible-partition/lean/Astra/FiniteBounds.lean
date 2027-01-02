module

public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

def D (n : ℕ) (t : ℝ) := S.model.entropy n t

def C₀ := 2*(8*S.upper+4)
def C₁ (t : ℝ) := 2*t*(8*S.upper^4+S.upper^3) + S.r^2*(qreal L-1)^2
def C₂ (t : ℝ) := 16*t*S.upper^4

def regular (n : ℕ) (t : ℝ) := 2*t*S.upper ≤ (n : ℝ)

omit [DecidableEq L] in
theorem small {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t) (hn : S.regular n t) :
    Small (t/n) S.upper := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨div_pos ht hp,S.upper_ge,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  unfold regular at hn
  linarith

theorem D_nonneg {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t) (hn : S.regular n t) :
    0 ≤ S.D n t := by
  have s := S.small ht hn
  unfold D Model.entropy divergence kl perspective
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro g _
  have hq := null_pos s.domain g
  exact mul_nonneg hq.le (Λ_nonneg (div_pos (mass_pos _ (valid s (S.bounded n)) g) hq))

theorem power_scale {n : ℕ} [NeZero n] (t : ℝ) :
    2*(S.P n t / (n : ℝ)^2) =
      S.r^2*S.E n t - S.r^2*(qreal L-1)^2/n := by
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linarith [S.projection n t]

theorem secant_scale {n : ℕ} [NeZero n] {u t : ℝ} (hu : 0 < u) (hut : u < t)
    (hn : S.regular n t) :
    (t-u)*(S.P n u / (n : ℝ)^2) ≤ (8*S.upper+4)*(S.D n t - S.D n u)
        + (t-u) * (t*(8*S.upper^4+S.upper^3)/n) ∧
    S.D n t - S.D n u ≤ (t-u)*(4*(S.P n t / (n : ℝ)^2)+S.C₂ t/n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht := hu.trans hut
  have hh := S.upper_ge
  have hh' : 0 < S.upper := by linarith
  have hdiff := div_lt_div_of_pos_right hut hp
  have hab := secant (S.model.iid n) (S.small ht hn) (S.bounded n) (div_pos hu hp) hdiff
  let B := 8*S.upper^4+S.upper^3
  have hb : 0 < B := by unfold B; positivity
  have hcnt := edge_count n
  let d := fun v => divergence (S.model.iid n) (S.model.weights n) (v/n)
  have hD (v : ℝ) : S.D n v = d v / n := rfl
  have he : t/n - u/n = (t-u)/n := by ring
  rw [he] at hab
  have hm := sub_pos.mpr hut
  constructor
  · have hle : (t-u)/n * S.P n u ≤ (8*S.upper+4)*(d t - d u)
        + (t-u)/n * ((n : ℝ)^2*(t/n)*B) :=
      hab.1.trans (by unfold B; gcongr)
    rw [hD,hD]
    unfold B at hle
    have heq : (t-u)*(S.P n u/(n : ℝ)^2) = (t-u)/n * S.P n u/n := by field_simp
    rw [heq]
    apply (div_le_div_of_nonneg_right hle hp.le).trans_eq
    field_simp
  · have hle : d t - d u ≤ (t-u)/n*(4*S.P n t + (n : ℝ)^2*(16*(t/n)*S.upper^4)) :=
      hab.2.trans (by unfold P; gcongr)
    rw [hD,hD, ← sub_div]
    apply (div_le_div_of_nonneg_right hle hp.le).trans_eq
    unfold C₂
    field_simp

/-- Lower and upper KL secants for the simple graph with explicit O(1/n) errors. -/
theorem finite_bounds {n : ℕ} [NeZero n] {u t : ℝ} (hu : 0 < u) (hut : u < t)
    (hn : S.regular n t) :
    (t-u)*(S.r^2*S.E n u) ≤ S.C₀*(S.D n t - S.D n u) + (t-u)*(S.C₁ t/n) ∧
    S.D n t - S.D n u ≤ (t-u)*(2*S.r^2*S.E n t + S.C₂ t/n) := by
  obtain ⟨hl,hr⟩ := S.secant_scale hu hut hn
  have hmul (s : ℝ) := congrArg (fun x => (t-u)*x) (S.power_scale (n := n) s)
  have hd : 0 ≤ (t-u)*(S.r^2*(qreal L-1)^2/n) :=
    mul_nonneg (sub_nonneg.mpr hut.le) (by positivity)
  constructor
  · unfold C₀ C₁
    have he := hmul u
    simp only [div_eq_mul_inv] at hl he ⊢
    linarith
  · linarith [hmul t]

end Astra.Sym

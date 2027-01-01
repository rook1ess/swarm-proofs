module
public import Swarm.Bands
public import Swarm.Checks

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} [Fintype ι] {L : Finset ℝ} {p q : Law ι}

def loss (D U : Mat ι) : ℝ := ∑ e, (U e - D e)^2
def cost (L : Finset ℝ) (D : Mat ι) (p : Law ι) : ℝ :=
  ∑ e, ∑ h ∈ L, p e h * (h - D e)^2

def Optimal (L : Finset ℝ) (D : Mat ι) (p : Law ι) :=
  Feasible L p ∧ ∀ q, Feasible L q → cost L D p ≤ cost L D q

/-- The rational square certificate of Checks.band_sum, splitting the
weight at an atom into q and p-q before summation. -/
theorem weighted_bound (hp : Feasible L p) (hq : Third L p q)
    (a : Mat ι) (y : Law ι)
    (he : (∑ e, ∑ h ∈ L, signed p q e h * y e h ^ 2) ≤ 0) :
    ∑ e, a e ^ 2 ≤ 779 * ∑ e, ∑ h ∈ L, p e h * (a e - y e h)^2 := by
  have h (e) : 8320 * a e ^ 2 ≤
      6480000 * (∑ h ∈ L, p e h * (a e - y e h)^2) +
      50625 * (∑ h ∈ L, signed p q e h * y e h ^ 2) := by
    have z : (∑ h ∈ L, (8320*p e h + 163840*(3*q e h-p e h)) * a e ^ 2) =
        8320 * a e ^ 2 := by
      rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
        ← mul_sum,hq.mass,hp.prob]
      ring
    rw [← z,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := hq.sub e i hi
    unfold signed
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (125*y e i-128*a e)),
      mul_nonneg h₁ (sq_nonneg (135*y e i-128*a e))]
  have hc := sum_le_sum (s := univ) (fun e _ => h e)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hc
  have hn : 0 ≤ ∑ e, ∑ i ∈ L, p e i * (a e - y e i)^2 :=
    sum_nonneg fun e _ => sum_nonneg fun i hi => mul_nonneg (hp.nn e i hi) (sq_nonneg _)
  linarith only [hc,hn,he]

theorem sign_eq (u d : ℝ) : (u-d)^2 = max (u-d) 0 ^ 2 + max (d-u) 0 ^ 2 := by
  simp only [max_def]
  split_ifs <;> first | ring1 | nlinarith

theorem sign_le (u d h : ℝ) :
    (max (u-d) 0 - max (u-h) 0)^2 + (max (d-u) 0 - max (h-u) 0)^2 ≤ (h-d)^2 := by
  simpa only [neg_sub,show u-d-(u-h) = h-d by ring] using RoundingChecks.split_sign (u-d) (u-h)

variable [DecidableEq ι] {f : ℝ → Forest ι} {Q : Forest ι}

/-- Rounding for every feasible height law and every sequence of legal choices. -/
theorem rounding (D : Mat ι) (hL : L.Nonempty) (hp : Feasible L p)
    (run : Run (tail L p) L f Q) : loss D (first L f) ≤ 779 * cost L D p := by
  have l := run.layers hp
  have c := l.cut hL
  obtain ⟨q,hq,he⟩ := nine_pos hp hL l c
  obtain ⟨r,hr,hf⟩ := nine_neg hp hL l c
  let U := first L f
  have h1 := weighted_bound hp hq (fun e => max (U e-D e) 0) (fun e h => max (U e-h) 0) he
  have h2 := weighted_bound hp hr (fun e => max (D e-U e) 0) (fun e h => max (h-U e) 0) hf
  unfold loss cost
  simp_rw [sign_eq (first L f _) (D _)]
  rw [sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro e _
  rw [← sum_add_distrib]
  refine sum_le_sum fun h hh => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sign_le ..) (hp.nn e h hh)

#print axioms weighted_bound
#print axioms rounding
end Fit
end
end

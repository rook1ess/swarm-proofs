module
public import Visibility.RatioVariance
public import Visibility.ReplicaUnion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Truncation
open Real Pin
variable {X Y : Type*} [Fintype X] [Fintype Y] {P Q : FiniteLaw Y} {n V B T : ℝ}

theorem weighted_log {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (D : ℝ) :
    log r ≤ (1-z)*r + z*D + (log r-D)^2/n + n*z := by
  have hv := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) (sub_nonneg.mpr hz.2)
  have hu : z*(log r-D) ≤ (log r-D)^2/n + n*z := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hn]
    nlinarith only [sq_nonneg (log r-D - n*z/2),sq_nonneg (n*z),
      mul_le_mul_of_nonneg_left (show z^2 ≤ z by nlinarith [hz.1,hz.2]) (sq_nonneg n)]
  linarith only [hv,hu,hz.2]

theorem remove (hp : ∀ g, 0 < P.weight g) (hq : ∀ g, 0 < Q.weight g)
    (hn : 0 < n) (z : Y → ℝ) (hz : ∀ g, z g ∈ Set.Icc (0:ℝ) 1)
    (hvar : P.expect (fun g => (logRatio P Q g - KL P Q)^2) ≤ n*V)
    (hb : n * P.expect z ≤ B) (hB : 2*B ≤ n)
    (ht : P.expect (fun g => (1-z g)*(P.weight g/Q.weight g)) ≤ T) :
    KL P Q ≤ 2*(T+V+B) := by
  have h := expect_mono P fun g =>
    weighted_log (div_pos (hp g) (hq g)) (hz g) hn (KL P Q)
  rw [expect_add,expect_add,expect_add,expect_mul_right,expect_div,expect_mul_left] at h
  have hh : P.expect z ≤ 1/2 := by
    apply (mul_le_mul_iff_right₀ hn).mp
    linarith
  have hj := mul_le_mul_of_nonneg_right hh (kl_nonneg hp hq)
  have hv := (div_le_iff₀' hn).mpr hvar
  unfold logRatio at hv
  change KL P Q ≤ _ at h
  linarith only [h,hj,hv,hb,ht]

def partialMoment (p : FiniteLaw X) (A : X → FiniteLaw Y) (Q : FiniteLaw Y)
    (E : X → X → Prop) :=
  twice p fun x y => (1-hit (E x) y) * Q.expect
    (fun g => ((A x).weight g / Q.weight g) * ((A y).weight g / Q.weight g))

def bad (p : FiniteLaw X) (A : X → FiniteLaw Y) (E : X → X → Prop) (g : Y) :=
  twice (p.posterior A g) fun x => hit (E x)

theorem bad_range (p : FiniteLaw X) (A : X → FiniteLaw Y)
    (E : X → X → Prop) (g : Y) : bad p A E g ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(twice_const _ 0).symm.le.trans (twice_mono _ fun x y => (hit_mem (E x) y).1),
    (twice_mono _ fun x y => (hit_mem (E x) y).2).trans_eq (twice_const _ 1)⟩

theorem partial_eq (p : FiniteLaw X) (A : X → FiniteLaw Y) (E : X → X → Prop)
    (hq : ∀ g, 0 < Q.weight g) :
    (p.output A).expect (fun g => (1-bad p A E g)*((p.output A).weight g/Q.weight g)) =
    partialMoment p A Q E := by
  let f := fun x y => 1-hit (E x) y
  have he (g : Y) : 1-bad p A E g = twice (p.posterior A g) f := by
    simp only [bad,twice,f,expect_sub,expect_const]
  have hv (g : Y) :
      (p.output A).weight g * ((1-bad p A E g)*((p.output A).weight g/Q.weight g)) =
      Q.weight g * twice p (fun x y =>
        f x y * (((A x).weight g / Q.weight g) * ((A y).weight g / Q.weight g))) := by
    rw [he,show ∀ a b c : ℝ, a*(b*(a/c)) = a^2*b/c by intros;ring,double_bayes]
    unfold twice
    simp only [← expect_div,← expect_mul_left]
    apply expect_congr
    intro x
    apply expect_congr
    intro y
    have := hq g
    field_simp
  refine Eq.trans (b := Q.expect (fun g => twice p (fun x y =>
      f x y * (((A x).weight g / Q.weight g) * ((A y).weight g / Q.weight g)))))
    (Finset.sum_congr rfl fun g _ => hv g) ?_
  unfold twice partialMoment
  rw [swap_expect]
  apply expect_congr
  intro x
  rw [swap_expect]
  exact expect_congr _ fun y => expect_mul_left _ _ _

end Truncation
end Visibility

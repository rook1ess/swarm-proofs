module
public import Visibility.DriftEntropy
public import Visibility.DriftSquare
public import Visibility.PredictiveKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift
open Astra.Binary

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

variable {c a d b : ℝ} {w v h : X → I → ℝ} (m : FiniteLaw X)

def correction (w h : X → I → ℝ) (c : ℝ) (g : Obs I) (i : I) :=
  (post m w c g).expect fun x => (1-c)*h x i/(1-c*w x i)

theorem flux_formula (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ x, Valid (w x) c) (hv : ∀ x i, v x i = -a*w x i+h x i)
    (g : Obs I) (i : I) (hg : g i = false) :
    flux m w v c i (toggle i g) =
    mass m w c g * (c/(1-c)) * (-a*predict m w c g i + correction m w h c g i) := by
  rw [predict,correction,← expect_mul_left,← expect_add,mul_right_comm,weighted_post]
  unfold flux lift
  rw [← expect_mul_right]
  apply expect_congr
  intro x
  have hz : w x i ≠ 0 := right_ne_zero_of_mul (hw x i).1.ne'
  have he := (sub_pos.mpr hc.2).ne'
  dsimp only
  rw [trial_odds (hw x) g i hg,hv,oddsRatio]
  field_simp

theorem flux_pure (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ x, Valid (w x) c) (hv : ∀ x i, v x i = -a*w x i)
    (g : Obs I) (i : I) (hg : g i = false) :
    flux m w v c i (toggle i g) =
    mass m w c g * (c/(1-c)) * (-a*predict m w c g i) := by
  simpa [correction] using flux_formula m (h := fun _ _ => 0) (a := a) (v := v) hc hw
    (fun x i => by rw [hv,add_zero]) g i hg

omit [Fintype I] in
theorem cell_split {p q : Obs I → ℝ} {A B : I → Obs I → ℝ} {g : Obs I}
    {i : I} {u r r₀ e : ℝ} (hg : g i = false) (hp : 0 < p g) (hq : 0 < q g)
    (hl : 0 < r₀) (hu : 0 < u) (hr : 0 < r)
    (hP : p (toggle i g) = p g * r₀ * u) (hQ : q (toggle i g) = q g * r₀ * r)
    (hA : A i (toggle i g) = p g * r₀ * (-a*u+e))
    (hB : B i (toggle i g) = q g * r₀ * (-a*r)) :
    cell p q A B g i =
    p g * r₀ * ((-a*u+e)*Real.log (u/r) - (-a*r)*(u/r-1)) := by
  have he : p (toggle i g) / q (toggle i g) = p g / q g * (u/r) := by
    rw [hP,hQ]; field_simp
  simp only [cell,hg,Bool.false_eq_true,↓reduceIte,hA,hB,he,
    Real.log_mul (div_pos hp hq).ne' (div_pos hu hr).ne']
  field_simp
  ring

end Drift
end Visibility

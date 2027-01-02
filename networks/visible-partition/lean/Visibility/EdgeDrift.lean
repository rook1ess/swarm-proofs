module
public import Astra.Quadratic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift
open Astra.Binary

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

/-- The signed flux at an occupied coordinate. The speed may depend on
both the latent state and the coordinate. -/
def flux (m : FiniteLaw X) (w h : X → I → ℝ) (c : ℝ) (i : I) :=
  lift m w (fun x => h x i / w x i) c

def Changes (p : ℝ → Obs I → ℝ) (A : I → Obs I → ℝ) (s : ℝ) :=
  ∀ g, HasDerivAt (fun r => p r g) (∑ i, flow (A i) g i) s

variable {c s : ℝ}

theorem coin_slope {u : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt u v s)
    (h : c*u s ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    HasDerivAt (fun r => (coin (c*u r)).weight b) (if b then c*v else -(c*v)) s := by
  have ha := hd.const_mul c
  have he : ∀ᶠ r in 𝓝 s, clip (c*u r) = c*u r := by
    filter_upwards [ha.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with r hr
    exact clip_eq hr.1.le hr.2.le
  cases b
  · apply (ha.const_sub 1).congr_of_eventuallyEq
    filter_upwards [he] with r hr
    simp [coin,hr]
  · apply ha.congr_of_eventuallyEq
    filter_upwards [he] with r hr
    simp [coin,hr]

theorem trial_changes {u : ℝ → I → ℝ} {v : I → ℝ}
    (hd : ∀ i, HasDerivAt (fun r => u r i) (v i) s) (hw : Valid (u s) c) :
    Changes (fun r => (trial (u r) c).weight)
      (fun i g => v i / u s i * (trial (u s) c).weight g) s := by
  intro g
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i r => (coin (c * u r i)).weight (g i))
    (f' := fun i => if g i then c*v i else -(c*v i)) (fun i _ => coin_slope (hd i) (hw i) (g i))
  convert h using 1 <;> try rfl
  simp only [smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : u s i ≠ 0 := right_ne_zero_of_mul (hw i).1.ne'
  have ht : (coin (c*u s i)).weight true = c*u s i := clip_eq (hw i).1.le (hw i).2.le
  cases he : g i
  · simp only [flow,he,Bool.false_eq_true,↓reduceIte,trial_toggle,Bool.not_false,ht]
    field_simp
  · simp only [flow,he,↓reduceIte]
    rw [show (trial (u s) c).weight g = ∏ j, (coin (c*u s j)).weight (g j) from rfl,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),he,ht]
    field_simp

theorem mass_changes (m : FiniteLaw X) {u : ℝ → X → I → ℝ} {v : X → I → ℝ}
    (hd : ∀ x i, HasDerivAt (fun r => u r x i) (v x i) s)
    (hw : ∀ x, Valid (u s x) c) :
    Changes (fun r => mass m (u r) c) (flux m (u s) v c) s := by
  intro g
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun x r => m.weight x * (trial (u r x) c).weight g)
    fun x _ => ((trial_changes (u := fun r => u r x) (hd x) (hw x)) g).const_mul (m.weight x)
  convert h using 1 <;> try rfl
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : g i <;> simp [flow,he,flux,lift,expect,Finset.sum_neg_distrib]

end Drift
end Visibility

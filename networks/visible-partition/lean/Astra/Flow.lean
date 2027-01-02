module

public import Astra.Graph
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Astra.Binary
open Finset FiniteLaw Filter Topology

variable {I : Type*} [DecidableEq I]

abbrev Obs (I : Type*) := I → Bool

def toggle (i : I) (g : Obs I) := Function.update g i (!g i)

@[simp] theorem toggle_same (i : I) (g : Obs I) : toggle i g i = !g i := by
  simp [toggle]

@[simp] theorem toggle_ne {j i : I} (h : j ≠ i) (g : Obs I) : toggle i g j = g j :=
  Function.update_of_ne h _ _

@[simp] theorem toggle_twice (i : I) (g : Obs I) : toggle i (toggle i g) = g := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

def flipBit (i : I) : Equiv.Perm (Obs I) where
  toFun := toggle i
  invFun := toggle i
  left_inv := toggle_twice i
  right_inv := toggle_twice i

def flow (p : Obs I → ℝ) (g : Obs I) (i : I) :=
  if g i then p g else - p (toggle i g)

variable [Fintype I]

def velocity (p : Obs I → ℝ) (t : ℝ) (g : Obs I) := (∑ i, flow p g i) / t

def Evolves (p : ℝ → Obs I → ℝ) (t : ℝ) :=
  ∀ g, HasDerivAt (fun s => p s g) (velocity (p t) t g) t

theorem sum_flow (p f : Obs I → ℝ) (i : I) :
    ∑ g, flow p g i * f g =
    ∑ g, if g i then 0 else p (toggle i g) * (f (toggle i g) - f g) := by
  let a := fun g : Obs I => if g i then p g * f g else 0
  let b := fun g : Obs I => if g i then 0 else p (toggle i g) * f g
  calc
    _ = ∑ g, (a g - b g) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      cases h : g i <;> simp [a, b, flow, h]
    _ = ∑ g, (a (toggle i g) - b g) := by
      simp only [Finset.sum_sub_distrib]
      rw [show ∑ g, a (toggle i g) = ∑ g, a g from Equiv.sum_comp (flipBit i) a]
    _ = _ := by
      refine Finset.sum_congr rfl fun g _ => ?_
      cases h : g i <;> simp [a, b, h, mul_sub]

theorem sum_velocity (p f : Obs I → ℝ) (t : ℝ) :
    ∑ g, velocity p t g * f g =
    (∑ g, ∑ i, if g i then 0 else p (toggle i g) * (f (toggle i g) - f g)) / t := by
  simp only [velocity, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Obs I)))]
  exact Finset.sum_congr rfl fun i _ => sum_flow p f i

/-- Product Bernoulli laws solve a first order equation independent of the rates. -/
def trial (w : I → ℝ) (t : ℝ) := pi fun i => coin (t * w i)

def Valid (w : I → ℝ) (t : ℝ) := ∀ i, t * w i ∈ Set.Ioo (0 : ℝ) 1

theorem trial_pos {w : I → ℝ} {t : ℝ} (hw : Valid w t) (g : Obs I) :
    0 < (trial w t).weight g := by
  apply Finset.prod_pos
  intro i _
  simp only [coin, clip_eq (hw i).1.le (hw i).2.le]
  split
  · exact (hw i).1
  · exact sub_pos.mpr (hw i).2

theorem coin_deriv {t w : ℝ} (h : t*w ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    HasDerivAt (fun s => (coin (s*w)).weight b) (if b then w else -w) t := by
  have hc : ContinuousAt (fun s : ℝ => s*w) t := continuousAt_id.mul continuousAt_const
  have he : ∀ᶠ s in 𝓝 t, clip (s*w) = s*w := by
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds h)] with s hs
    exact clip_eq hs.1.le hs.2.le
  have hd : HasDerivAt (fun s => s*w) w t := by simpa using (hasDerivAt_id' t).mul_const w
  cases b
  · apply (hd.const_sub 1).congr_of_eventuallyEq
    filter_upwards [he] with s hs
    simp [coin, hs]
  · apply hd.congr_of_eventuallyEq
    filter_upwards [he] with s hs
    simp [coin, hs]

theorem trial_toggle (w : I → ℝ) (t : ℝ) (g : Obs I) (i : I) :
    (trial w t).weight (toggle i g) =
      (∏ j ∈ univ.erase i, (coin (t*w j)).weight (g j)) *
      (coin (t*w i)).weight (!g i) := by
  change (∏ j, (coin (t*w j)).weight (toggle i g j)) = _
  rw [← Finset.prod_erase_mul _ _ (mem_univ i), toggle_same]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [toggle_ne (mem_erase.mp hj).1]

theorem trial_evolves {w : I → ℝ} {t : ℝ} (ht : 0 < t) (hw : Valid w t) :
    Evolves (fun s => (trial w s).weight) t := by
  intro g
  have hd := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i s => (coin (s * w i)).weight (g i))
    (f' := fun i => if g i then w i else - w i) (fun i _ => coin_deriv (hw i) (g i))
  convert hd using 1 <;> try rfl
  simp only [velocity, Finset.sum_div, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_iff ht.ne']
  cases h : g i
  · simp only [flow, h, Bool.false_eq_true, ↓reduceIte, trial_toggle, Bool.not_false]
    rw [show (coin (t*w i)).weight true = t*w i from clip_eq (hw i).1.le (hw i).2.le]
    ring
  · simp only [flow, h, ↓reduceIte]
    change (∏ j, (coin (t*w j)).weight (g j)) = _
    rw [← Finset.prod_erase_mul _ _ (mem_univ i), h,
      show (coin (t*w i)).weight true = t*w i from clip_eq (hw i).1.le (hw i).2.le]
    ring

variable {X : Type*} [Fintype X]

def lift (m : FiniteLaw X) (w : X → I → ℝ) (f : X → ℝ) (t : ℝ) (g : Obs I) :=
  m.expect (fun x => f x * (trial (w x) t).weight g)

theorem lift_evolves (m : FiniteLaw X) {w : X → I → ℝ} (f : X → ℝ) {t : ℝ}
    (ht : 0 < t) (hw : ∀ x, Valid (w x) t) : Evolves (lift m w f) t := by
  intro g
  have hd := HasDerivAt.fun_sum (u := univ)
    (A := fun x s => m.weight x * (f x * (trial (w x) s).weight g))
    fun x _ => ((trial_evolves ht (hw x) g).const_mul (f x)).const_mul (m.weight x)
  convert hd using 1 <;> try rfl
  simp only [velocity, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (univ : Finset X))]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : g i <;> simp [flow, h, lift, FiniteLaw.expect, Finset.sum_neg_distrib]

end Astra.Binary

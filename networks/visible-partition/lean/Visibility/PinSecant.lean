module
public import Visibility.PinCost
public import Visibility.PinnedCriterion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X A I : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
theorem pins_sub (m : ℕ) (F G : Eval X) :
    randomPins p V m (fun Q => F Q - G Q) P =
      randomPins p V m F P - randomPins p V m G P := by
  simp only [randomPins,step_sub,Finset.sum_sub_distrib,sub_div]

end Pin

namespace GraphKL
open Astra.Binary Pin
variable {X I J A : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype A] [DecidableEq A] {s t b d : ℝ} {w : X → I → ℝ} (P : FiniteLaw X)

def reference (I : Type*) [Fintype I] [DecidableEq I] (t : ℝ) := trial (fun _ : I => 1) t

theorem price_eq (ht : t ∈ Set.Ioo (0:ℝ) 1) (w : X → I → ℝ) :
    divergence P w t = price (kernel w t) (reference I t) P := by
  let q := reference I t
  let p := obsLaw P w t
  have he (g : Obs I) : q.weight g * Λ (p.weight g / q.weight g) =
      p.weight g * Real.log (p.weight g / q.weight g) - p.weight g + q.weight g := by
    have hh : 0 < q.weight g := null_pos ht g
    unfold Λ
    field_simp
  change (∑ g, q.weight g * Λ (p.weight g / q.weight g)) = KL p q
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, p.total, q.total, sub_add_cancel]
  rfl

def edgeInfo (w : X → I → ℝ) : Eval X := fun Q => ∑ i, Λ (Q.expect fun x => w x i)

theorem prediction_condition (w : X → I → ℝ) (t : ℝ) :
    prediction P w t = condition (kernel w t) (edgeInfo w) P := by
  unfold condition edgeInfo
  rw [expect_fintype_sum]
  rfl

variable (p : FiniteLaw J) (V : J → X → A) {m : ℕ}

def pinnedInfo (m : ℕ) (w : X → I → ℝ) (t : ℝ) :=
  condition (kernel w t) (randomPins p V m (edgeInfo w)) P

theorem pins_prediction (m : ℕ) (w : X → I → ℝ) (t : ℝ) :
    randomPins p V m (fun Q => prediction Q w t) P = pinnedInfo P p V m w t := by
  simp only [prediction_condition]
  exact (condition_pins P (kernel w t) p V m (edgeInfo w)).symm

theorem pins_divergence (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (hm : 0 < m) :
    randomPins p V m (fun Q => divergence Q w t) P - divergence P w t ∈
      Set.Icc (0:ℝ) ((m:ℝ)*Fintype.card A) := by
  simp only [price_eq _ sm.domain]
  exact cost (kernel w t) (reference I t) P p V
    (fun x g => trial_pos (valid sm (hw.bounded hd) x) g) (null_pos sm.domain) hm

theorem pin_secant (hd : 0 < d) (sm : Small t b) (hw : Box w d b) (hm : 0 < m)
    (hs : 0 < s) (hst : s < t) :
    (t-s)*(pinnedInfo P p V m w s - (Fintype.card I:ℝ)*(t*edgeCost d b)) -
      m*(Fintype.card A:ℝ) ≤ divergence P w t - divergence P w s ∧
    divergence P w t - divergence P w s ≤
      (t-s)*(pinnedInfo P p V m w t + (Fintype.card I:ℝ)*(t*edgeCost d b)) +
        m*(Fintype.card A:ℝ) := by
  let D := fun t (Q : FiniteLaw X) => divergence Q w t
  let E := fun t (Q : FiniteLaw X) => prediction Q w t
  let c := (Fintype.card I:ℝ)*(t*edgeCost d b)
  have h₁ := pins_mono p V P m (F := fun Q => (t-s)*(E s Q - c))
    (G := fun Q => D t Q - D s Q) fun Q => (sandwich Q hd sm hw hs hst).1
  have h₂ := pins_mono p V P m (G := fun Q => (t-s)*(E t Q + c))
    (F := fun Q => D t Q - D s Q) fun Q => (sandwich Q hd sm hw hs hst).2
  rw [pins_mul,pins_sub,pins_const _ _ _ _ hm,pins_sub] at h₁
  rw [pins_mul,pins_add,pins_const _ _ _ _ hm,pins_sub] at h₂
  unfold E D c at h₁ h₂
  rw [pins_prediction] at h₁ h₂
  have hu := pins_divergence P p V hd sm hw hm
  have hv := pins_divergence P p V hd (sm.reduce hs hst.le) hw hm
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

end GraphKL
end Visibility

module
public import Visibility.PinRemove

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A W : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)

def success (good : W → X → Prop) (w : FiniteLaw X → W) (P : FiniteLaw X) :=
  prob P (good (w P))

def covered {J : Type*} (good : W → X → Prop) (w : J → W) (x : X) := ∃ j, good (w j) x

omit [Fintype I] in
theorem join_proposals {J : Type*} (v : X → A) (good : W → X → Prop) (w : A → J → W) :
    (marginal P v).expect (fun a => prob (given P v a) (covered good (w a))) ≤
      prob P (covered good (fun z : A × J => w z.1 z.2)) := by
  let s := covered good (fun z : A × J => w z.1 z.2)
  have h (a : A) : prob (given P v a) (covered good (w a)) ≤ prob (given P v a) s :=
    prob_mono _ fun x ⟨j,hj⟩ => ⟨⟨a,j⟩,hj⟩
  exact ((marginal P v).expect_mono h).trans_eq (tower P v (hit s))

variable [Nonempty I] [Nonempty A]

omit [Nonempty A] in
theorem step_list (good : W → X → Prop) (w : FiniteLaw X → W) (k : ℕ) :
    ∃ U : (Fin k → A) → W, steps p V k (success good w) P ≤ prob P (covered good U) := by
  induction k generalizing P with
  | zero =>
    refine ⟨fun _ => w P,?_⟩
    exact prob_mono P fun _ h => ⟨Fin.elim0,h⟩
  | succ k ih =>
    let G := steps p V k (success good w)
    let H := fun i => (marginal P (V i)).expect fun a => G (given P (V i) a)
    obtain ⟨i,hi⟩ := p.expect_le_max H
    choose U hU using fun a => ih (given P (V i) a)
    refine ⟨fun y => U (y 0) (Fin.tail y),?_⟩
    rw [succ]
    apply hi.trans
    apply ((marginal P (V i)).expect_mono hU).trans
    apply (join_proposals P (V i) good U).trans
    apply prob_mono
    rintro x ⟨⟨a,y⟩,hy⟩
    exact ⟨Fin.cons a y,by simpa using hy⟩

theorem random_list (good : W → X → Prop) (w : FiniteLaw X → W) {m : ℕ} (hm : 0 < m) :
    ∃ U : (Fin m → A) → W, randomPins p V m (success good w) P ≤ prob P (covered good U) := by
  classical
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range m)
    (fun i => steps p V i (success good w) P) (Finset.nonempty_range_iff.mpr hm.ne')
  obtain ⟨U,hU⟩ := step_list p V P good w k
  let e := Fin.castLE ((Finset.mem_range.mp hk).le)
  refine ⟨fun y => U (y ∘ e),?_⟩
  apply le_trans _ (hU.trans ?_)
  · rw [randomPins,div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
    exact (Finset.sum_le_sum h).trans_eq (by simp)
  · apply prob_mono
    rintro x ⟨y,hy⟩
    have hi : Function.Injective e := Fin.castLE_injective _
    let z := fun _ : Fin m => Classical.arbitrary A
    exact ⟨Function.extend e y z,by simpa only [Function.extend_comp hi y z] using hy⟩

end Pin
end Visibility

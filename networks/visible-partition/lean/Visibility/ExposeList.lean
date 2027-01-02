module
public import Visibility.UniformDraws
public import Visibility.SparseDecision

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {L X I Y : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  (V : I → X → L)

def expose : List I → Eval X → Eval X
  | [], F => F
  | i::l, F => condition (reveal (V i)) (expose l F)

theorem expose_pos (l : List I) {F : Eval X} (hf : ∀ Q, 0 ≤ F Q) (P : FiniteLaw X) :
    0 ≤ expose V l F P := by
  induction l generalizing P with
  | nil => exact hf P
  | cons i l ih => exact expect_nonneg _ fun _ => ih _

theorem expose_next [Fintype I] (l : List I) (p : FiniteLaw I) (F : Eval X) :
    expose V l (next p V F) = next p V (expose V l F) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [expose,expose,ih]
    exact funext fun P => condition_next P _ _ _ _

theorem cover_pins [Fintype I] [Nonempty I] [DecidableEq I] [Fintype Y]
    {r m : ℕ} (hr : 2*r ≤ Fintype.card I) (hm : 0 < m) (hm' : 4*r ≤ m)
    (P : FiniteLaw X) (K : X → FiniteLaw Y) {F : Eval X} (hf : ∀ Q, 0 ≤ F Q)
    {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ l : List I, r ≤ l.toFinset.card → v ≤ condition K (expose V l F) P) :
    v ≤ 2 * condition K (randomPins (uniform I) V m F) P := by
  let p := uniform I
  let U := fun l k => condition K (expose V l (steps p V k F)) P
  have hs (l : List I) (k : ℕ) : U l (k+1) = p.expect (fun i => U (i::l) k) := by
    unfold U
    rw [Pin.succ,expose_next]
    change (P.output K).expect (fun y => p.expect fun i => condition (reveal (V i))
      (expose V l (steps p V k F)) (P.posterior K y)) = _
    rw [swap_expect]
    rfl
  have h₀ (l : List I) : 0 ≤ U l 0 := expect_nonneg _ fun _ => expose_pos V l hf _
  have h' := cover_sum hr U hs h₀ hv h m []
  have he (k : ℕ) : U [] k = steps p V k (condition K F) P := condition_steps P K p V k F
  simp only [missing,List.toFinset_nil,Finset.card_empty,Nat.sub_zero,he] at h'
  rw [condition_pins,randomPins,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hm)]
  have hx : 4*(r:ℝ) ≤ m := by exact_mod_cast hm'
  unfold p at h'
  linarith only [h',mul_le_mul_of_nonneg_right hx hv]

variable {n : ℕ} {A : Type*}

def reads (S : Finset (Fin n)) (w : Labels n L → A) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → w x = w y

theorem read_bound (H : A → Labels n L → ℝ) {F : Eval (Labels n L)}
    (hf : ∀ Q a, Q.expect (H a) ≤ F Q)
    (l : List (Fin n)) (P : FiniteLaw (Labels n L)) (w : Labels n L → A)
    (hw : reads l.toFinset w) :
    P.expect (fun x => H (w x) x) ≤ expose (SBM.labelsAt n) l F P := by
  induction l generalizing P w with
  | nil =>
    have : Nonempty (Labels n L) := by
      by_contra hx
      have : IsEmpty (Labels n L) := not_nonempty_iff.mp hx
      have := P.total
      simp at this
    obtain ⟨x₀⟩ := this
    apply le_trans _ (hf P (w x₀))
    exact le_of_eq (expect_congr P fun x => by rw [hw x x₀ (by simp)])
  | cons i l ih =>
    let w' (a : L) (x : Labels n L) := w (Function.update x i a)
    have hu (a) : reads l.toFinset (w' a) := by
      intro x y h
      apply hw
      intro j hj
      by_cases he : j = i
      · subst j; simp
      · rw [Function.update_of_ne he,Function.update_of_ne he]
        exact h j (by simpa [he] using hj)
    let v := SBM.labelsAt (L := L) n i
    apply le_trans _ ((marginal P v).expect_mono (fun a => ih (given P v a) (w' a) (hu a)))
    unfold marginal given
    rw [disintegrate P (reveal v) (fun x a => H (w' a x) x)]
    exact le_of_eq (expect_congr P fun x => by simp [expect,reveal,v,SBM.labelsAt,w'])

end Pin
end Visibility

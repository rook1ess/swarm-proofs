module
public import Visibility.Columns

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin Astra.Binary GraphKL
variable {X Y L I : Type*} [Fintype X] [Fintype Y] [Fintype L] [Fintype I] [DecidableEq L]
    {t : ℝ}

theorem expect_deriv (P : FiniteLaw X) {F : ℝ → X → ℝ} {G : X → ℝ}
    (h : ∀ x, HasDerivAt (fun s => F s x) (G x) t) :
    HasDerivAt (fun s => P.expect (F s)) (P.expect G) t :=
  HasDerivAt.fun_sum fun x _ => (h x).const_mul _

namespace Pin
variable (p : FiniteLaw I) (V : I → X → L) (P : FiniteLaw X)
    {F : ℝ → Eval X} {G : Eval X}

theorem steps_deriv (h : ∀ Q, HasDerivAt (fun s => F s Q) (G Q) t) (k : ℕ) :
    HasDerivAt (fun s => steps p V k (F s) P) (steps p V k G P) t := by
  induction k generalizing P with
  | zero => exact h P
  | succ k ih =>
    simp only [Pin.succ,Pin.next]
    exact expect_deriv _ fun _ => expect_deriv _ fun _ => ih _

theorem pins_deriv (h : ∀ Q, HasDerivAt (fun s => F s Q) (G Q) t) (m : ℕ) :
    HasDerivAt (fun s => randomPins p V m (F s) P) (randomPins p V m G P) t :=
  (HasDerivAt.fun_sum (u := Finset.range m) fun k _ => steps_deriv p V P h k).div_const _

theorem pins_abs {m : ℕ} (hm : 0 < m) {F : Eval X} {a : ℝ} (h : ∀ Q, |F Q| ≤ a) :
    |randomPins p V m F P| ≤ a := by
  have hl := pins_mono p V P m (F := fun _ => -a) (G := F) (fun Q => (abs_le.mp (h Q)).1)
  have hu := pins_mono p V P m (G := fun _ => a) (F := F) (fun Q => (abs_le.mp (h Q)).2)
  rw [pins_const _ _ _ _ hm] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

end Pin

namespace SBM
variable {n m : ℕ} [NeZero n] (M : SBM L) {d b : ℝ}

def rawD (t : ℝ) (P : FiniteLaw (Labels n L)) :=
  divergence P (M.weights n) (t/n)

def rawG (t : ℝ) (P : FiniteLaw (Labels n L)) :=
  gradient P (M.weights n) (t/n)

omit [DecidableEq L] [NeZero n] in
theorem raw_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (P : FiniteLaw (Labels n L)) :
    HasDerivAt (fun s => M.rawD s P) (M.rawG t P / n) t := by
  have h := divergence_deriv P sm.domain (valid sm (w := M.weights n)
    (fun x _ => ⟨M.positive _ _,hu _ _⟩))
  have he := h.comp t ((hasDerivAt_id' t).div_const (n:ℝ))
  rwa [mul_one_div] at he

theorem gradient_error (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hm : 0 < m) (P : FiniteLaw (Labels n L)) :
    |randomPins (uniform (Fin n)) (labelsAt n) m (M.rawG t) P / (n:ℝ)^2 -
      condition (M.channel t) (M.localH m) P| ≤ slopeCost (L := L) d b t m n := by
  let p := uniform (Fin n)
  let V := labelsAt (L := L) n
  let J := fun Q => prediction Q (M.weights n) (t/n)
  let c := t/n * edgeCost d b
  have h₁ : |randomPins p V m (M.rawG t) P - randomPins p V m J P| ≤
      (Fintype.card (Edge n):ℝ)*c := by
    rw [← pins_sub]
    exact pins_abs p V P hm (fun Q => rate_error Q hd sm (M.edge_box hw))
  apply (abs_sub_le _ (randomPins p V m J P / (n:ℝ)^2) _).trans
  rw [slopeCost,add_comm (samplingCost (L := L) _ _ _ _)]
  apply add_le_add
  · have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity)]
    exact h₁.trans ((mul_le_mul_of_nonneg_right (edge_count n)
      (mul_pos sm.pos (cost_pos hd sm.hpos)).le).trans_eq (mul_comm _ _))
  · unfold J
    rw [pins_prediction,Model.channel_eq,pinnedInfo,condition,condition,← expect_div,← expect_sub]
    exact abs_expect_le _ fun _ => M.sampled_error _ hd sm.top hw hm

end SBM
end Visibility

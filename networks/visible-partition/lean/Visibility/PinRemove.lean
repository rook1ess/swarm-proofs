module
public import Visibility.PinConcentration
public import Visibility.Window

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (f : A → ℝ) (P : FiniteLaw X)

abbrev Weight (I : Type*) := I → Set.Icc (-1:ℝ) 1

def reward (w : Weight I) := P.expect fun x => |p.expect fun i => (w i).val * f (V i x)|

def advantage (P : FiniteLaw X) := p.expect fun i => (P.expect fun x => f (V i x))^2

omit [Fintype A] [DecidableEq A] in
theorem advantage_nonneg : 0 ≤ advantage p V f P := expect_nonneg _ fun _ => sq_nonneg _

omit [Fintype A] [DecidableEq A] in
theorem reward_nonneg (w : Weight I) : 0 ≤ reward p V f P w := expect_nonneg _ fun _ => abs_nonneg _

omit [Fintype A] [DecidableEq A] in
theorem initial {B : ℝ} (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) :
    ∃ w : Weight I, advantage p V f P ≤ B * reward p V f P w := by
  let g := fun i => P.expect fun x => f (V i x)
  let w : Weight I := fun i => ⟨g i / B,abs_le.mp (by
    rw [abs_div,abs_of_pos hB,div_le_one hB]
    exact abs_expect_le _ fun _ => hf _)⟩
  refine ⟨w,?_⟩
  have he : advantage p V f P =
      B * P.expect fun x => p.expect fun i => (w i).val * f (V i x) := by
    rw [swap_expect,← expect_mul_left]
    refine expect_congr _ fun i => ?_
    rw [expect_mul_left]
    change g i ^ 2 = B * (g i/B * g i)
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (expect_mono _ fun _ => le_abs_self _) hB.le

theorem guess [Nonempty A] (v : X → A) (w : A → Weight I) :
    ∃ a, (marginal P v).expect (fun b => reward p V f (given P v b) (w b)) ≤
      (Fintype.card A:ℝ) * reward p V f P (w a) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => reward p V f P (w i))
    Finset.univ_nonempty
  refine ⟨a,?_⟩
  have h (b : A) : (marginal P v).weight b * reward p V f (given P v b) (w b) ≤
      reward p V f P (w a) := by
    apply le_trans _ (ha b (Finset.mem_univ _))
    unfold reward
    rw [given_mean]
    apply expect_mono
    intro x
    exact mul_le_of_le_one_left (abs_nonneg _) (by unfold indic; split <;> norm_num)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun b _ => h b)).trans_eq (by simp)

theorem steps_remove [Nonempty I] [Nonempty A] {B : ℝ} (hB : 0 < B)
    (hf : ∀ a, |f a| ≤ B) (k : ℕ) :
    ∃ w, steps p V k (advantage p V f) P ≤ (Fintype.card A:ℝ)^k * B * reward p V f P w := by
  induction k generalizing P with
  | zero => rw [pow_zero,one_mul]; exact initial p V f P hB hf
  | succ k ih =>
    let G := steps p V k (advantage p V f)
    let H := fun i => (marginal P (V i)).expect fun a => G (given P (V i) a)
    obtain ⟨i,hi⟩ := p.expect_le_max H
    choose w hw using fun a => ih (given P (V i) a)
    obtain ⟨a,ha⟩ := guess p V f P (V i) w
    refine ⟨w a,?_⟩
    rw [succ]
    apply hi.trans
    apply ((marginal P (V i)).expect_mono hw).trans
    rw [expect_mul_left]
    apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (Fintype.card A:ℝ)^k * B)).trans_eq
    rw [pow_succ]
    ring

theorem random_remove [Nonempty I] [Nonempty A] {B : ℝ} (hB : 0 < B)
    (hf : ∀ a, |f a| ≤ B) {m : ℕ} (hm : 0 < m) :
    ∃ w, randomPins p V m (advantage p V f) P ≤
      (Fintype.card A:ℝ)^m * B * reward p V f P w := by
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range m)
    (fun k => steps p V k (advantage p V f) P) (Finset.nonempty_range_iff.mpr hm.ne')
  obtain ⟨w,hw⟩ := steps_remove p V f P hB hf k
  have hp : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  refine ⟨w,?_⟩
  apply le_trans _ (hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (Finset.mem_range.mp hk).le) hB.le)
    (reward_nonneg _ _ _ _ w)))
  rw [randomPins,div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
  exact (Finset.sum_le_sum h).trans_eq (by simp)

end Pin

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (t : ℝ) (f : L → ℝ)

def pinned (m n : ℕ) := if hn : 0 < n then
  have : NeZero n := ⟨hn.ne'⟩
  let p := uniform (Fin n)
  let V := fun (i : Fin n) (x : Labels n L) => x i
  (M.law n t).expect fun g =>
    Pin.randomPins p V m (Pin.advantage p V f) (M.post t g)
  else 0

/-- Removing a bounded number of index-label observations costs at most
a fixed q^m factor. No runtime bound or external random bits are required. -/
theorem remove_pins {B : ℝ} (hB : 0 < B) (hf : ∀ a, |f a| ≤ B)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ x : Score n, M.pinned t f m n ≤ (Fintype.card L:ℝ)^m * B * M.gain t f x := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Nonempty L := M.inhabited
  let p := uniform (Fin n)
  let V := fun (i : Fin n) (x : Labels n L) => x i
  choose w hw using fun g : Graph n => Pin.random_remove p V f (M.post t g) hB hf hm
  refine ⟨w,?_⟩
  rw [pinned,dite_eq_left hn]
  apply ((M.law n t).expect_mono hw).trans_eq
  rw [expect_mul_left,gain,Model.joint,expect_bind,
    ← disintegrate (M.iid n) (M.channel t) (fun y g => correlation f w (y,g))]
  apply congrArg ((Fintype.card L:ℝ)^m * B * ·)
  apply expect_congr
  intro g
  apply expect_congr
  intro y
  unfold p V
  rw [correlation,signedSum,expect_uniform,Fintype.card_fin]

end SBM
end Visibility

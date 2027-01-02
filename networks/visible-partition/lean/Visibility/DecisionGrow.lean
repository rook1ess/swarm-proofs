module
public import Visibility.PinLoss

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

theorem expect_add_const {X : Type*} [Fintype X] (P : FiniteLaw X) (f : X → ℝ) (c : ℝ) :
    P.expect (fun x => f x + c) = P.expect f + c := by rw [expect_add,expect_const]

namespace Menu
open Pin Grow Astra.Binary
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {t b B : ℝ} {n : ℕ} [NeZero n]

omit [Fintype L] [DecidableEq L] [Nonempty A] [Fintype A] in
theorem add_coord (h : ∀ a i, |D.reward a i| ≤ B)
    (a : Fin n → A) (a₀ : A) (x : Labels n L) (i : L) :
    D.gain a x ≤ D.gain (Grow.cons a₀ a) (Grow.cons i x) + 2*B/(n+1) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have he : D.avg (Grow.cons a₀ a) (Grow.cons i x) - D.avg a x =
      (D.reward a₀ i - D.avg a x)/(n+1) := by
    simp only [avg,expect_uniform,Fintype.card_fin,Nat.cast_succ]
    rw [Fin.sum_univ_succ]
    simp only [cons_zero,cons_succ]
    field_simp
    ring
  have hb : |D.avg a x| ≤ B := abs_expect_le _ fun _ => h _ _
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans ((D.lip _ _).trans _)
  rw [abs_sub_comm,he,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (h _ _) hb)) (by positivity)

omit [DecidableEq L] in
theorem extend_value (h : ∀ a i, |D.reward a i| ≤ B) (P : FiniteLaw (Labels n L)) :
    D.value P ≤ D.value (M.extend P) + 2*B/(n+1) := by
  obtain ⟨a,ha⟩ := D.optimal P
  let c := Classical.arbitrary A
  rw [ha]
  apply le_trans _ (add_le_add (D.payoff_le (M.extend P) (Grow.cons c a)) le_rfl)
  rw [M.extend_eval,← expect_add_const]
  apply le_trans (M.prior.expect_const _).symm.le
  apply expect_mono
  intro i
  rw [← expect_add_const]
  exact expect_mono _ fun x => D.add_coord h a c x i

omit [DecidableEq L] in
theorem value_split (sm : Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (h : ∀ a i, |D.reward a i| ≤ B)
    (P : FiniteLaw (Labels n L)) :
    condition (M.channel (oldDensity n t)) D.value P ≤
      condition (M.channel t) D.value (M.extend P) + 2*B/(n+1) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [M.condition_split hn sm hu,condition,condition,← expect_add_const]
  apply expect_mono
  intro g
  apply (D.extend_value M h _).trans
  apply add_le_add _ le_rfl
  rw [SBM.inspectTest,← M.inspect_output]
  exact D.refines _ _

def decision (t : ℝ) (m n : ℕ) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    M.graphEval (n := n) t m D.value
  else 0

theorem decision_eq (t : ℝ) (m : ℕ) :
    D.decision M t m n = M.graphEval (n := n) t m D.value := by
  rw [decision,dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]

end Menu
end Visibility

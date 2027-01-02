module
public import Visibility.GroupsCollect

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Rules for changing the order of the observations. -/

set_option linter.unusedSectionVars false

namespace Twin
open Pin Real Astra.Binary
variable {X Y Y' S : Type*} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype S] [DecidableEq S]
  {Z : S → Type*} [∀ s, Fintype (Z s)] (H : (s : S) → Side X (Z s))

theorem averaged_mono (p : S → ℝ) {F G : Pair X} (h : ∀ P Q, F P Q ≤ G P Q)
    (P Q : FiniteLaw X) : averaged H p F P Q ≤ averaged H p G P Q :=
  expect_mono _ fun _ => twin_mono _ _ _ _ h

theorem averaged_add (p : S → ℝ) (F G : Pair X) (P Q : FiniteLaw X) :
    averaged H p (fun P Q => F P Q+G P Q) P Q = averaged H p F P Q+averaged H p G P Q := by
  simp only [averaged,twin_add,expect_add]

theorem averaged_mul (p : S → ℝ) (c : ℝ) (F : Pair X) (P Q : FiniteLaw X) :
    averaged H p (fun P Q => c*F P Q) P Q = c*averaged H p F P Q := by
  simp only [averaged,twin_mul,expect_mul_left]

theorem averaged_const (p : S → ℝ) (c : ℝ) (P Q : FiniteLaw X) :
    averaged H p (fun _ _ => c) P Q = c := by
  simp only [averaged,twin_const,expect_const]

theorem averaged_nonneg (p : S → ℝ) {F : Pair X} (h : ∀ P Q, 0 ≤ F P Q)
    (P Q : FiniteLaw X) : 0 ≤ averaged H p F P Q :=
  expect_nonneg _ fun _ => twin_nonneg _ _ _ _ h

/-- Observations can be made in any order. -/
theorem twin_averaged (W W' : Side X Y) (p : S → ℝ) (F : Pair X) (P Q : FiniteLaw X) :
    twin W.kernel W'.kernel (averaged H p F) P Q =
      averaged H p (twin W.kernel W'.kernel F) P Q := by
  have h : twin W.kernel W'.kernel (averaged H p F) P Q =
      (coins p).expect fun B => twin W.kernel W'.kernel
        (twin (shown H B).kernel (shown H B).kernel F) P Q := by
    simp only [twin,averaged]
    exact swap_expect _ _ _
  rw [h]
  exact expect_congr _ fun B => twin_comm _ _ _ _ _ _ _

/-- A common experiment keeps the two laws equal. -/
theorem twin_diag (K : X → FiniteLaw Y) {F G : Pair X} (h : ∀ P, F P P = G P P)
    (P : FiniteLaw X) : twin K K F P P = twin K K G P P :=
  expect_congr _ fun _ => h _

theorem averaged_diag (p : S → ℝ) {F G : Pair X} (h : ∀ P, F P P = G P P)
    (P : FiniteLaw X) : averaged H p F P P = averaged H p G P P :=
  expect_congr _ fun _ => twin_diag _ h _

theorem cost_reindex (e : Y ≃ Y') {K K' : X → FiniteLaw Y} {R R' : X → FiniteLaw Y'}
    (h : ∀ x y, (K x).weight y = (R x).weight (e y))
    (h' : ∀ x y, (K' x).weight y = (R' x).weight (e y)) (P Q : FiniteLaw X) :
    cost K K' P Q = cost R R' P Q := by
  have hp (y) : (P.output K).weight y = (P.output R).weight (e y) := by
    change P.expect _ = P.expect _
    simp only [h]
  have hq (y) : (Q.output K').weight y = (Q.output R').weight (e y) := by
    change Q.expect _ = Q.expect _
    simp only [h']
  rw [cost,KL,cost,KL,expect,expect,← e.sum_comp]
  exact Finset.sum_congr rfl fun y _ => by rw [hp,hq]

/-- The two ways of splitting the relative entropy of two experiments. -/
theorem cost_exchange (W W' : Side X Y) (V V' : Side X Y') (P Q : FiniteLaw X) :
    cost W.kernel W'.kernel P Q+twin W.kernel W'.kernel (cost V.kernel V'.kernel) P Q =
      cost V.kernel V'.kernel P Q+twin V.kernel V'.kernel (cost W.kernel W'.kernel) P Q := by
  rw [← cost_append,← cost_append]
  exact cost_reindex (Equiv.prodComm Y Y') (fun x y => mul_comm _ _) (fun x y => mul_comm _ _) P Q

/-- For a common experiment, seen first, only the other experiment costs. -/
theorem cost_first (W W' : Side X Y) (V : Side X Y') (P : FiniteLaw X) :
    twin V.kernel V.kernel (cost W.kernel W'.kernel) P P =
      cost W.kernel W'.kernel P P+twin W.kernel W'.kernel (cost V.kernel V.kernel) P P := by
  rw [cost_exchange,cost_self,zero_add]

end Twin

namespace Split
open SBM MarkFlow Twin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (π : Grouping L C) {n : ℕ} {r z : ℝ}

theorem twin_window {Y : Type*} [Fintype Y] (W W' : Side (Labels n L) Y)
    (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    twin W.kernel W'.kernel (window π z F) P Q = window π z (twin W.kernel W'.kernel F) P Q := by
  have h (r : ℝ) : thin π r (twin W.kernel W'.kernel F) P Q =
      ∑ y, (P.output W.kernel).weight y*thin π r F (P.posterior W.kernel y)
        (Q.posterior W'.kernel y) := (twin_averaged _ W W' _ F P Q).symm
  unfold window
  simp only [h]
  rw [intervalIntegral.integral_finsetSum fun y _ =>
    (thin_integrable π F _ _ _ _).const_mul _]
  simp only [intervalIntegral.integral_const_mul]
  rfl

theorem window_diag {F G : Pair (Labels n L)} (h : ∀ P, F P P = G P P)
    (P : FiniteLaw (Labels n L)) : window π z F P P = window π z G P P := by
  unfold window
  congr 1
  funext r
  exact averaged_diag _ _ h P

/-- The window as a finite sum with fixed weights. -/
theorem window_expand (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    window π z F P Q = ∑ B : Obs (Fin n),
      (∫ r in (z/2)..z, (coins fun _ : Fin n => r).weight B)*
        twin (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel F P Q := by
  have hc (B : Obs (Fin n)) : Continuous fun r : ℝ => (coins fun _ : Fin n => r).weight B := by
    change Continuous fun r : ℝ => ∏ j, (coin (1*r)).weight (B j)
    exact continuous_finsetProd _ fun j _ => coin_continuous (B j)
  simp only [window,thin,averaged,expect]
  rw [intervalIntegral.integral_finsetSum fun B _ =>
    ((hc B).intervalIntegrable _ _).mul_const _]
  simp only [intervalIntegral.integral_mul_const]

theorem window_deriv {F : ℝ → Pair (Labels n L)} {F' : Pair (Labels n L)} {s : ℝ}
    (h : ∀ P Q, HasDerivAt (fun t => F t P Q) (F' P Q) s) (P Q : FiniteLaw (Labels n L)) :
    HasDerivAt (fun t => window π z (F t) P Q) (window π z F' P Q) s := by
  simp only [window_expand]
  exact HasDerivAt.fun_sum fun B _ => (HasDerivAt.fun_sum fun y _ =>
    (h _ _).const_mul _).const_mul _

theorem twin_deriv {X Y : Type*} [Fintype X] [Fintype Y] (K K' : X → FiniteLaw Y)
    {F : ℝ → Pair X} {F' : Pair X} {s : ℝ}
    (h : ∀ P Q, HasDerivAt (fun t => F t P Q) (F' P Q) s) (P Q : FiniteLaw X) :
    HasDerivAt (fun t => twin K K' (F t) P Q) (twin K K' F' P Q) s :=
  HasDerivAt.fun_sum fun _ _ => (h _ _).const_mul _

/-- The relative entropy carried by the thin layer itself. -/
def windowCost (z : ℝ) : Pair (Labels n L) := fun P Q =>
  ∫ r in (z/2)..z, averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q

theorem averagedCost_continuous (P Q : FiniteLaw (Labels n L)) :
    Continuous fun r => averagedCost (fun j : Fin n => pin π j) (fun _ => r) P Q := by
  apply continuous_finsetSum
  intro B _
  refine Continuous.mul ?_ continuous_const
  change Continuous fun r : ℝ => ∏ j, (coin (1*r)).weight (B j)
  exact continuous_finsetProd _ fun j _ => coin_continuous (B j)

/-- Seen after the graph, the thin layer costs at most the whole. -/
theorem windowCost_le {Y : Type*} [Fintype Y] (hz : 0 ≤ z) (W W' : Side (Labels n L) Y)
    (P : FiniteLaw (Labels n L)) :
    twin W.kernel W'.kernel (windowCost π z) P P ≤
      window π z (cost W.kernel W'.kernel) P P := by
  have hc (P Q) := (averagedCost_continuous π (n := n) P Q).intervalIntegrable
    (μ := MeasureTheory.volume) (z/2) z
  have h : twin W.kernel W'.kernel (windowCost π z) P P = ∫ r in (z/2)..z,
      twin W.kernel W'.kernel (averagedCost (fun j : Fin n => pin π j) (fun _ => r)) P P := by
    simp only [twin,expect,windowCost]
    rw [intervalIntegral.integral_finsetSum fun y _ => (hc _ _).const_mul _]
    simp only [intervalIntegral.integral_const_mul]
  rw [h]
  have hi : Continuous fun r => twin W.kernel W'.kernel
      (averagedCost (fun j : Fin n => pin π j) (fun _ => r)) P P :=
    continuous_finsetSum _ fun y _ => continuous_const.mul (averagedCost_continuous π _ _)
  refine intervalIntegral.integral_mono_on (by linarith) (hi.intervalIntegrable _ _)
    (thin_integrable π _ P P _ _) fun r _ => ?_
  have hs : twin W.kernel W'.kernel (averagedCost (fun j : Fin n => pin π j) (fun _ => r)) P P =
      (coins fun _ : Fin n => r).expect fun B => twin W.kernel W'.kernel
        (cost (shown (fun j => pin π j) B).kernel (shown (fun j => pin π j) B).kernel) P P := by
    simp only [twin,averagedCost]
    exact swap_expect _ _ _
  rw [hs]
  refine expect_mono _ fun B => ?_
  rw [cost_first]
  exact le_add_of_nonneg_left (cost_nonneg W W' P P)

end Split
end Visibility

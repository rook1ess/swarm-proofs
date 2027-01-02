module
public import Visibility.BoostedProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

def Budget (C : ℝ) : Prop := ∃ J : Eval X,
  (∀ k : ℕ, Controls W (copies V k) J) ∧
  ∀ Q, excess V J Q ≤ C*gapInfo V Q

variable {A : Type*} [Fintype A] {U : Side X Y} {H : Side X A}

theorem excess_add (F G : Eval X) :
    excess W (fun Q => F Q+G Q) P = excess W F P + excess W G P := by
  simp only [excess,condition,expect_add];ring

theorem Budget.weaken (h : Budget U V C) (hc : C ≤ D) : Budget U V D := by
  obtain ⟨J,hJ,h⟩ := h
  exact ⟨J,hJ,fun Q => (h Q).trans (mul_le_mul_of_nonneg_right hc (gap_nonneg Q V))⟩

theorem Budget.append (h : Budget U V C) (g : Budget H V D) :
    Budget (U.append H) V (C+D) := by
  obtain ⟨J,hJ,h⟩ := h
  obtain ⟨K,hK,g⟩ := g
  refine ⟨fun Q => J Q+K Q,fun k =>
    Controls.append U _ H (hJ k) (hK k),fun Q => ?_⟩
  rw [excess_add,add_mul]
  exact add_le_add (h Q) (g Q)

theorem Budget.repeat (h : Budget U V C) (k : ℕ) :
    Budget (copies U k) V (k*C) := by
  obtain ⟨J,hJ,h⟩ := h
  refine ⟨fun Q => k*J Q,fun l => Controls.batch U _ (hJ l) k,fun Q => ?_⟩
  rw [excess_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h Q) (Nat.cast_nonneg _)

theorem own_budget {a b : ℝ} (ha : 0 < a) (h : Band W a b) (hc : 0 < C)
    (hr : Retains W C) :
    Budget W W (4*(1+b/a)/C) := by
  refine ⟨_,fun k => mark_controls W _ ha h hc hr,fun Q => ?_⟩
  rw [excess_mul];exact le_rfl

theorem budget_variance (hk : 0 < k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : Budget W V C) (g : Budget (later W V k) V C)
    (hv : VarianceBound P (later W V k) D)
    (gv : VarianceBound P (later (later W V k) V k) D)
    (hb : ∀ x y, |V.direct x y| ≤ B) :
    signalVariance P (later W V k) V ≤
      3*variation P W V k ^ 2 +
      (2*k*B^2 + 3*(D*(k*(2*B)^2+C*variation P W V k)))/(k:ℝ)^2 := by
  obtain ⟨J,hJ,h⟩ := h
  obtain ⟨K,hK,g⟩ := g
  exact controlled_variance P W V hk hc hd (hJ k) (hK k) h g hv gv hb

end MarkFlow
end Visibility

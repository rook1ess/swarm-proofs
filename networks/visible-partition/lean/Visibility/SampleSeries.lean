module
public import Visibility.DrawSites

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {X I A Y J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A] [Fintype Y]

theorem expect_limit (P : FiniteLaw X) {l : Filter J} {f : J → X → ℝ} {g : X → ℝ}
    (h : ∀ x, Tendsto (fun j => f j x) l (𝓝 (g x))) :
    Tendsto (fun j => P.expect (f j)) l (𝓝 (P.expect g)) :=
  tendsto_finsetSum _ fun x _ => (h x).const_mul _

theorem expect_series (P : FiniteLaw X) {f : J → X → ℝ} {g : X → ℝ}
    (h : ∀ x, HasSum (fun j => f j x) (g x)) :
    HasSum (fun j => P.expect (f j)) (P.expect g) :=
  hasSum_sum fun x _ => (h x).mul_left _

namespace Pin
variable (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X) (K : X → FiniteLaw Y)
    {l : Filter J} {F : J → Eval X} {G : Eval X}

theorem step_limit (h : ∀ Q, Tendsto (fun j => F j Q) l (𝓝 (G Q))) (k : ℕ) (Q : FiniteLaw X) :
    Tendsto (fun j => steps p V k (F j) Q) l (𝓝 (steps p V k G Q)) := by
  induction k generalizing Q with
  | zero => exact h Q
  | succ k ih =>
    simp only [succ,next]
    exact expect_limit _ fun i => expect_limit _ fun a => ih _

theorem sample_limit (h : ∀ Q, Tendsto (fun j => F j Q) l (𝓝 (G Q))) (m : ℕ) :
    Tendsto (fun j => sample p V P K m (F j)) l (𝓝 (sample p V P K m G)) := by
  apply expect_limit
  intro y
  exact (tendsto_finsetSum _ fun k _ => step_limit p V h k (P.posterior K y)).div_const _

theorem sample_majorant {m : ℕ} (hm : 0 < m) {D : J → Eval X} {d : ℝ}
    (hs : ∀ Q, HasSum (fun j => F j Q) (G Q)) (hle : ∀ j Q, |F j Q| ≤ D j Q)
    (hd : HasSum (fun j => sample p V P K m (D j)) d) :
    sample p V P K m (fun Q => |G Q|) ≤ d := by
  have h := sample_limit p V P K (F := fun (s : Finset J) Q => |∑ j ∈ s, F j Q|)
    (G := fun Q => |G Q|) (l := atTop) (fun Q => (hs Q).abs) m
  apply le_of_tendsto_of_tendsto h hd
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← sample_sum p V P K s hm D]
  exact sample_mono p V P K m fun Q => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => hle j Q)

end Pin
end Visibility

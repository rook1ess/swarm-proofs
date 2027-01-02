module
public import Visibility.MarkedGates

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [DecidableEq L] [Nonempty L] (H : Side L Y) {T U : ℝ}

universe u

include hd hw in
theorem marked_increment {J : ℝ} (hJ : 0 ≤ J) (hT : 0 < T) (hU : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ T →
      ∀ {A : Type u} [Fintype A] (S : Side L A), MomentBound S J →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let G := baseData M S sm (fun a j => (hw a j).2)
      let R := site (boost H) n
      let g := observed (M.iid n) G R n R.info
      let L₀ := g (z+s)-g (z-s)
      (∀ u, HasDerivAt (fieldPrice (M.iid n) G R n) (g u) u) ∧
      fieldVariance (M.iid n) G R n z ≤ C*(L₀^2 + (s+L₀)/(n*s^2)) := by
  obtain ⟨C,hc,h⟩ := marked_gates M hd hw H hJ hT hU hb
  refine ⟨C,hc,?_⟩
  intro n _ t sm ht A _ S hS z s hs hz hu G R g L₀
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact ⟨field_deriv _ _ _ hn,from_gates (M.iid n) G R hn hs hz hu (h n t sm ht S hS)⟩

theorem marked_window {J : ℝ} (hJ : 0 ≤ J) (hT : 0 < T) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∃ b : ℝ, ∃ sm : Small (t/n) b, ∃ hu : ∀ a i, M.kernel a i ≤ b,
      ∀ {A : Type u} [Fintype A] (S : Side L A), MomentBound S J →
      let G := baseData M S sm hu
      let R := site (boost H) n
      let g := observed (M.iid n) G R n R.info
      (∀ u, HasDerivAt (fieldPrice (M.iid n) G R n) (g u) u) ∧
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
        let L₀ := g (z+s)-g (z-s)
        fieldVariance (M.iid n) G R n z ≤ C*(L₀^2 + (s+L₀)/(n*s^2)) := by
  obtain ⟨a,B,ha,hB,h⟩ := M.two_sided_bound
  obtain ⟨C,hc,he⟩ := marked_increment M ha h H hJ hT hU hB
  refine ⟨C,hc,?_⟩
  filter_upwards [small_eventually hT hB] with n hn
  intro _ t ht
  have hs := hn.2.reduce (div_pos ht.1 hn.1) (div_le_div_of_nonneg_right ht.2 hn.1.le)
  refine ⟨B,hs,(fun a i => (h a i).2),?_⟩
  intro A _ S hS
  exact ⟨field_deriv _ _ _ hn.1,
    fun z s hs' hz hu => (he n t hs ht.2 S hS z s hs' hz hu).2⟩

end MarkFlow
end Visibility

module
public import Visibility.BranchLimit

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

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

variable {T : Type*} [Fintype T] (J : Side L T) {c s : ℝ}

variable [DecidableEq L] [Nonempty L] {E R : ℝ}
universe v

def Contains (H : Side L Z) (U : Side L O) (J : Side L T) (c : ℝ) : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], Part (site H n) (site U n) (site J n) c

omit [DecidableEq L] [Nonempty L] [NeZero n] in
theorem rate_continuous (a s : ℝ) : Continuous (windowRate a s) := by
  unfold windowRate;fun_prop

include hd hw in
theorem component_variance (hc : Contains (boost H) U J c) (hD : 0 ≤ D)
    (hE : 0 < E) (hR : 0 ≤ R) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ E →
      ∀ {A : Type v} [Fintype A] (S : Side L A), MomentBound S D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ R →
      let G := baseData M S sm (fun a j => (hw a j).2)
      mixedVariance (M.iid n) G (site J n) (site (boost H) n) n z ≤
        C * windowRate n s (width (M.iid n) (site J n) G n z s) := by
  obtain ⟨b₀,_,h₀⟩ := U.direct_bound
  let B₀ := exp (2*b₀)
  have hp := (hc 1).pos
  have hs' := (hc 1).small
  have hm := bounded_moments U h₀
  have hB : 0 ≤ B₀ := (exp_pos _).le
  have hK : 0 ≤ D*exp (R*B₀) := by positivity
  obtain ⟨K,hk,he⟩ := marked_increment M hd hw H hK hE hR hb
  refine ⟨K*c⁻¹^3,by positivity,?_⟩
  intro n _ t sm ht A _ S hS z s hs hz hR' G
  let P := M.iid n
  let u := fun a j => (hw a j).2
  let F := site (boost H) n
  let L₀ := partialWidth P F (site U n) G n c z s
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h₁ := hs.le.trans hz
  have h₂ := mul_nonneg h₁ (sub_nonneg.mpr hs')
  have h₃ := (mul_le_of_le_one_right h₁ (sub_le_self _ hp.le)).trans hR'
  have hv := split_variance M P sm S (boost H) U u J (hc n) h₁
  have hwid := split_width M P sm S (boost H) U u h₁ hs' s
  have hlim := ((rate_continuous n (s*c)).continuousAt.tendsto.comp hwid).const_mul K
  have hg : mixedVariance P G (site J n) F n z ≤ K*windowRate n (s*c) L₀ := by
    apply le_of_tendsto_of_tendsto hv hlim
    filter_upwards [augmented_moment (n := n) hm hB hS h₂ h₃] with p h
    exact (he n t sm ht _ h (z*c) (s*c) (mul_pos hs hp)
      (mul_le_mul_of_nonneg_right hz hp.le) ((mul_le_of_le_one_right h₁ hs').trans hR')).2
  obtain ⟨hl,hg'⟩ := width_bounds P F (site U n) (site J n) G (hc n) hn.le hs hz
  rw [mul_assoc]
  exact hg.trans (mul_le_mul_of_nonneg_left (partial_rate hn hs hp hs' hl hg') hk.le)

end MarkFlow
end Visibility

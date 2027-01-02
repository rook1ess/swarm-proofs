module
public import Visibility.MomentChoice

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {C : Type*} [Fintype C] {s b δ : ℝ}

def scale (C : Type*) [Fintype C] : ℝ := (Fintype.card C:ℝ) + Fintype.card C + 1

theorem scale_pos (C : Type*) [Fintype C] : 0 < scale C := by unfold scale; positivity

def level (i : Orders C) := (i.val:ℝ)/scale C

theorem level_interval (i : Orders C) : level i ∈ Set.Icc (0:ℝ) 1 := by
  have h := scale_pos C
  refine ⟨div_nonneg (Nat.cast_nonneg _) h.le,(div_le_one h).mpr ?_⟩
  unfold scale
  exact_mod_cast i.isLt.le

def nodes (s : ℝ) (x : C → ℝ) (a : C) := Real.exp (-(s/scale C * x a))

theorem nodes_pow (x : C → ℝ) (i : Orders C) (a : C) :
    (nodes s x a)^i.val = Real.exp (-(level i*s*x a)) := by
  rw [nodes,← Real.exp_nat_mul,level]
  congr 1
  ring

theorem nodes_mem (hs : 0 < s) {x : C → ℝ} (hx : ∀ a, 0 ≤ x a) : nodes s x ∈ cube C :=
  ⟨fun _ => (Real.exp_pos _).le,fun a => Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (div_pos hs (scale_pos _)).le (hx a)))⟩

def spaced (C : Type*) [Fintype C] (s b δ : ℝ) :=
  nodes s '' {x : C → ℝ | x ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => b) ∧
    ∀ a i, a ≠ i → δ ≤ |x a - x i|}

theorem spaced_compact (C : Type*) [Fintype C] (s b δ : ℝ) :
    IsCompact (spaced C s b δ) := by
  let T := {x : C → ℝ | ∀ a i, a ≠ i → δ ≤ |x a - x i|}
  have ht : IsClosed T := by
    unfold T
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((continuous_apply a).sub (continuous_apply i)).abs)
  have hc : Continuous (fun x : C → ℝ => nodes s x) := by unfold nodes; fun_prop
  exact (isCompact_Icc.inter_right ht).image hc

theorem spaced_distinct (hs : 0 < s) (hδ : 0 < δ) (x : C → ℝ)
    (h : x ∈ spaced C s b δ) : Function.Injective x := by
  obtain ⟨v,⟨_,hv⟩,rfl⟩ := h
  intro a i he
  by_contra ha
  have h := hv a i ha
  have he' := mul_left_cancel₀ (div_pos hs (scale_pos C)).ne'
    (neg_injective (Real.exp_injective he))
  rw [he',sub_self,abs_zero] at h
  exact hδ.not_ge h

end ScoreTest
end Visibility

module

public import Astra.Marks

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]

def HasSupport (F : FiniteLaw X → ℝ) :=
  ∀ p, ∃ g : X → ℝ, p.expect g = F p ∧ ∀ r, r.expect g ≤ F r

namespace FiniteLaw

def Garbled (K : X → FiniteLaw Y) (R : X → FiniteLaw Z) :=
  ∃ B : Z → FiniteLaw Y, ∀ x, K x = (R x).output B

theorem after_garble (p : FiniteLaw X) {K : X → FiniteLaw Y} {R : X → FiniteLaw Z}
    (h : Garbled K R) {F : FiniteLaw X → ℝ} (hf : HasSupport F) :
    p.after K F ≤ p.after R F := by
  obtain ⟨B,hB⟩ := h
  choose g hg hl using hf
  let f (x : X) (y : Y) := g (p.posterior K y) x
  have he : p.after K F = p.expect (fun x => (K x).expect (f x)) := by
    rw [← disintegrate]
    simp only [f,hg,after]
  rw [he]
  have hh : p.expect (fun x => (K x).expect (f x)) =
      (p.output R).expect (fun z =>
        (p.posterior R z).expect (fun x => (B z).expect (f x))) := by
    rw [disintegrate]
    exact p.expect_congr fun x => by rw [hB,output_expect]
  rw [hh]
  apply expect_mono
  intro z
  rw [swap_expect _ (B z) f]
  exact (expect_mono _ (fun _ => hl _ (p.posterior R z))).trans_eq (expect_const _ _)

theorem after_preserves {F : FiniteLaw X → ℝ} (hf : HasSupport F)
    (K : X → FiniteLaw Y) : HasSupport (fun p => p.after K F) := by
  intro p
  choose g hg hl using hf
  let f (x : X) (y : Y) := g (p.posterior K y) x
  refine ⟨fun x => (K x).expect (f x),?_,?_⟩
  · rw [← disintegrate]; simp only [f,hg,after]
  intro r
  rw [← disintegrate]
  exact expect_mono _ fun _ => hl _ _

end FiniteLaw

theorem Signal.cost_support (K : Signal X Y) : HasSupport K.cost := by
  intro p
  refine ⟨fun x => (K.send x).expect (K.logMix p), (output_expect _ _ _).symm,?_⟩
  intro r
  rw [← output_expect,Signal.cost]
  have hh : (r.output K.send).expect (fun y => K.mix p y / K.mix r y) = 1 := by
    refine Eq.trans ?_ (K.base_mean p)
    unfold expect
    apply Finset.sum_congr rfl
    intro y _
    rw [K.output_eq,mul_assoc,mul_div_cancel₀ _ (K.mix_pos r y).ne']
  have he (y : Y) : K.logMix p y - K.logMix r y ≤ K.mix p y / K.mix r y - 1 := by
    rw [Signal.logMix,Signal.logMix,← Real.log_div (K.mix_pos p y).ne' (K.mix_pos r y).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (K.mix_pos _ _) (K.mix_pos _ _))
  have h := (r.output K.send).expect_mono he
  rw [expect_sub,expect_sub,hh,expect_const,sub_self,sub_nonpos] at h
  exact h

theorem site_support {L : Type*} [Fintype L] [DecidableEq L] (f : X → L)
    {g : Msg L → ℝ} (hg : Supported g) :
    HasSupport (fun p : FiniteLaw X => g (p.belief f)) := by
  intro p
  obtain ⟨c,hc,hl⟩ := hg.2 (p.belief f)
  have he (q : FiniteLaw X) : linearTest c (q.belief f) = q.expect (fun x => c (f x)) := by
    rw [← q.belief_eval f c]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨fun x => c (f x),(he _).symm.trans hc,fun r => (he _).symm.le.trans (hl _)⟩

theorem avgBelief_garble {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
    (p : FiniteLaw (Labels n L))
    {K : Labels n L → FiniteLaw Y} {R : Labels n L → FiniteLaw Z}
    (h : Garbled K R) : Refines (avgBelief p K) (avgBelief p R) := by
  intro f hf
  rw [avgBelief_int,avgBelief_int]
  simp only [after,empirical_int]
  rw [swap_expect (p.output K) (uniform (Fin n)),swap_expect (p.output R) (uniform (Fin n))]
  apply expect_mono
  intro i
  exact p.after_garble h (F := fun r => f (siteBelief r i))
    (site_support (fun x : Labels n L => x i) hf)

end Astra

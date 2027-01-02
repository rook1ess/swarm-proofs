module

public import Astra.GraphCore

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type} [Fintype L] {f g : Msg L → ℝ} {d e : Msg L → Msg L → ℝ}
    {μ ν : Law L}

structure HasChord (f : Msg L → ℝ) (d : Msg L → Msg L → ℝ) : Prop where
  cont : Continuous f
  zero : ∀ u, d u u = 0
  line : ∀ u, ∃ c : L → ℝ, ∀ v, f v = linearTest c v + d u v

namespace HasChord

theorem combo (hf : HasChord f d) (hg : HasChord g e) (a b : ℝ) :
    HasChord (fun u => a*f u+b*g u) (fun u v => a*d u v+b*e u v) := by
  refine ⟨(continuous_const.mul hf.cont).add (continuous_const.mul hg.cont),
    fun u => by simp only [hf.zero,hg.zero,mul_zero,add_zero],?_⟩
  intro u
  obtain ⟨c,hc⟩ := hf.line u
  obtain ⟨r,hr⟩ := hg.line u
  exact ⟨fun i => a*c i+b*r i,fun v => by rw [linear_two,hc,hr]; ring⟩

theorem sum {I : Type} (s : Finset I) (f : I → Msg L → ℝ) (d : I → Msg L → Msg L → ℝ)
    (h : ∀ i, HasChord (f i) (d i)) :
    HasChord (fun u => ∑ i ∈ s, f i u) (fun u v => ∑ i ∈ s, d i u v) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).cont,
    fun u => Finset.sum_eq_zero fun i _ => (h i).zero u,?_⟩
  intro u
  choose c hc using fun i => (h i).line u
  refine ⟨fun a => ∑ i ∈ s, c i a,fun v => ?_⟩
  simp_rw [fun i => hc i v]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [linearTest,Finset.sum_mul]
  exact Finset.sum_comm

theorem mono (hf : HasChord f d) (hr : Refines μ ν) (hn : ∀ x y, 0 ≤ d x y) :
    0 ≤ gapEval ν μ f := by
  apply sub_nonneg.mpr
  apply hr
  refine ⟨hf.cont,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hf.line x
  exact ⟨c,by rw [hc x,hf.zero,add_zero],fun y => (le_add_of_nonneg_right (hn x y)).trans_eq (hc y).symm⟩

theorem compare (hf : HasChord f d) (hg : HasChord g e) (hr : Refines μ ν)
    (a b : ℝ) (hh : ∀ x y, a*d x y ≤ b*e x y) :
    a*gapEval ν μ f ≤ b*gapEval ν μ g := by
  have h := (hf.combo hg (-a) b).mono hr fun x y => by linarith only [hh x y]
  rw [linear_gap _ _ _ _ hf.cont hg.cont] at h
  linarith

end HasChord

def purity (u : Msg L) := ∑ i, u.val i^2
def chordSq (u v : Msg L) := ∑ i, (v.val i-u.val i)^2

theorem purity_chord : HasChord (purity (L := L)) chordSq := by
  refine ⟨continuous_finsetSum _ fun i _ => (coord_cont i).pow 2,by simp [chordSq],fun u => ?_⟩
  let c := fun i => 2*u.val i
  refine ⟨fun i => 1*c i+(-purity u),fun v => ?_⟩
  rw [linear_combo,one_mul]
  unfold linearTest purity chordSq
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold c; ring

theorem chord_nonneg (u v : Msg L) : 0 ≤ chordSq u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem purity_mono (hr : Refines μ ν) : 0 ≤ gapEval ν μ purity :=
  purity_chord.mono hr chord_nonneg

end Astra

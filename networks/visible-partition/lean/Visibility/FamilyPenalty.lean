module
public import Visibility.SiteFamily

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open Visibility.Star
variable {R C r ε : ℝ}

omit [DecidableEq L] in
theorem gap_cont (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) :
    Continuous (fun z : Law L × Law L => radius (gap z.1 z.2) hd b r) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply radius_tendsto hd hb hr (fun _ => gap_norm _ _)
  intro f
  exact (((eval_cont f).comp continuous_fst).sub
    ((eval_cont f).comp continuous_snd)).tendsto x

omit [DecidableEq L] in
theorem site_penalty (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s t : Set.Icc (0:ℝ) R) (x : Signals L C) (μ ν : Law L),
    |siteFamily M R C ((s,x),μ) - siteFamily M R C ((t,x),ν)| ≤
      ε+B*(|s.val-t.val|+radius (gap μ ν) hd b r ^ 2) := by
  let X := SiteIndex L R C × Set.Icc (0:ℝ) R × Law L × Law L
  let f := fun p : X => |siteFamily M R C (p.1,p.2.2.1) -
    siteFamily M R C ((p.2.1,p.1.2),p.2.2.2)|
  let g := fun p : X => |p.1.1.val-p.2.1.val|+radius (gap p.2.2.1 p.2.2.2) hd b r ^ 2
  have hf : Continuous f := by
    have hx := site_family_cont M R C
    unfold f
    exact ((hx.comp (continuous_fst.prodMk (by fun_prop))).sub
      (hx.comp (by fun_prop))).abs
  have hg : Continuous g := by
    exact Continuous.add (by fun_prop) (((gap_cont (L := L) hd hb hr).comp
      (continuous_snd.comp continuous_snd)).pow 2)
  have hz (p : X) (_ : p ∈ Set.univ) (he : g p = 0) : f p ≤ 0 := by
    obtain ⟨⟨s,x⟩,t,μ,ν⟩ := p
    change |s.val-t.val|+radius (gap μ ν) hd b r ^ 2 = 0 at he
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (sq_nonneg _)).mp he
    have hs : s = t := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h₁))
    have hu := separates hd hb hr.le (sq_eq_zero_iff.mp h₂)
    subst t
    subst ν
    simp [f]
  obtain ⟨B,hB,h⟩ := compact_penalty isClosed_univ hf hg
    (fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)) hz hε
  exact ⟨B,hB,fun s t x μ ν => h ((s,x),t,μ,ν) (Set.mem_univ _)⟩

end Side
end Visibility

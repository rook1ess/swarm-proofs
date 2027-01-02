module
public import Visibility.FamilyPenalty

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow Visibility.Star
variable {R C s r ε : ℝ}
universe v

theorem site_comparison (R C : ℝ) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ (s t : ℝ), s ∈ Set.Icc (0:ℝ) R → t ∈ Set.Icc (0:ℝ) R →
    ∀ (n : ℕ) [NeZero n] (Q : FiniteLaw (Labels n L))
      (P : FiniteLaw (Labels (n+1) L)) (μ : Law L), M.HasPrior μ →
      W.adjustedPotential M s (emp Q) ≤
        W.potential M t μ + ε + B*(|s-t|+radius (gap (emp P) μ) hd b r ^ 2) +
          A*siteDist P Q := by
  obtain ⟨B,hb',hb''⟩ := site_penalty M R C hd hb hr (half_pos hε)
  obtain ⟨A,ha,ha'⟩ := shift_stable (site_family_cont M R C) (half_pos hε)
  refine ⟨A,B,ha,hb',?_⟩
  intro Y _ W hw s t hs ht n _ Q P μ hm
  let x := W.signalPoint hw
  let u := fun i => SBM.vertex i P
  let w := fun i => SBM.vertex i Q
  have hv := hb'' ⟨s,hs⟩ ⟨t,ht⟩ x (emp P) μ
  have hu := ha' n (⟨s,hs⟩,x) u w
  have hh : shiftDist u w ≤ siteDist P Q := by
    unfold shiftDist siteDist moveDist
    exact add_le_add (div_le_div_of_nonneg_right one_le_two (by positivity)) le_rfl
  have hc := (abs_le.mp hu).1
  have hg := (abs_le.mp hv).2
  rw [← W.potential_exact M ht.1 hm,W.site_value M hs hw,W.site_value M ht hw]
  change siteFamily M R C ((⟨s,hs⟩,x),Star.pool w) + _ ≤ _
  rw [emp_as_pool P] at hg ⊢
  dsimp only [x,u,w] at hc hg ⊢
  linarith only [hc,hg,mul_le_mul_of_nonneg_left hh ha]

end Side
end Visibility

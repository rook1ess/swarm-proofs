module
public import Visibility.AdjacentLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow Visibility.Star

def boundedSignals (L : Type*) [Fintype L] (C : ℝ) : Set (Msg L → ℝ) :=
  (Set.univ.pi (fun _ => Set.Icc (0:ℝ) (Fintype.card L))) ∩
    ⋂ u : Msg L, ⋂ v : Msg L,
      {f | |f u-f v| ≤ Fintype.card L*C*distance₁ u v}

abbrev Signals (L : Type*) [Fintype L] (C : ℝ) := ↥(boundedSignals L C)

instance compactSignals (L : Type*) [Fintype L] (C : ℝ) : CompactSpace (Signals L C) := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.inter_right (isCompact_univ_pi fun _ => isCompact_Icc)
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_le ((continuous_apply u).sub (continuous_apply v)).abs continuous_const

variable {C : ℝ}

omit [DecidableEq L] in
theorem signal_member (h : MomentBound W C) : (fun u => W.signal u) ∈ boundedSignals L C := by
  refine ⟨fun u _ => ?_,Set.mem_iInter.mpr fun u => Set.mem_iInter.mpr fun v => W.signal_lip h u v⟩
  dsimp only
  rw [W.signal_at]
  exact W.signal_range _

def signalPoint (h : MomentBound W C) : Signals L C := ⟨_,W.signal_member h⟩

omit [DecidableEq L] in
theorem continuous_signals (L : Type*) [Fintype L] (C : ℝ) :
    Continuous (fun p : Signals L C × Msg L => p.1.val p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f,u⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Continuous (fun p : Signals L C × Msg L =>
      Fintype.card L*C*distance₁ p.2 u + |p.1.val u-f.val u|) := by
    unfold distance₁
    exact (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      (((coord_cont a).comp continuous_snd).sub continuous_const).abs)).add
      (((continuous_apply u).comp (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const).abs
  have he := hh.tendsto (f,u)
  simp only [distance₁,sub_self,abs_zero,Finset.sum_const_zero,mul_zero,add_zero] at he
  apply squeeze_zero (fun _ => norm_nonneg _) _ he
  intro p
  have hb : |p.1.val p.2-p.1.val u| ≤ Fintype.card L*C*distance₁ p.2 u :=
    Set.mem_iInter.mp (Set.mem_iInter.mp p.1.property.2 p.2) u
  rw [norm_eq_abs]
  exact (abs_sub_le _ (p.1.val u) _).trans (add_le_add hb le_rfl)

def signalFamily (L : Type*) [Fintype L] (C : ℝ) : C(Signals L C,C(Msg L,ℝ)) :=
  ContinuousMap.curry ⟨_,continuous_signals L C⟩

omit [DecidableEq L] in
theorem signal_instance (h : MomentBound W C) :
    signalFamily L C (W.signalPoint h) = W.signal := rfl

end Side
end Visibility

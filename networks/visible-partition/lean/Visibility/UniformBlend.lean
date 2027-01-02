module
public import Visibility.NoiseBlend

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


def deep (ρ : ℝ) (u : Msg L) := ∀ i, ρ ≤ u.val i

omit [DecidableEq L] [Nonempty L] in
theorem deep_closed (ρ : ℝ) : IsClosed {u : Msg L | deep ρ u} := by
  rw [show {u : Msg L | deep ρ u} = ⋂ i, {u | ρ ≤ u.val i} by ext; simp [deep]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont i)

omit [DecidableEq L] [Nonempty L] in
theorem deep_interior (hp : 0 < ρ) (h : deep ρ z) : Interior z :=
  fun i => hp.trans_le (h i)

theorem blend_joint :
    Continuous (fun x : Msg L × Msg L => blend M x.1 x.2) := by
  simp only [blend,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    markRem,ContinuousMap.coe_mk,SBM.rem,Astra.Binary.remainder]
  have h := M.link_cont
  have hl := M.lambda_link_cont
  have hg := M.link_cont.log fun x => (M.link_pos x.1 x.2).ne'
  apply continuous_finsetSum
  intro i _
  have hu := ((noisy.post_cont i).comp (continuous_fst (Y := Msg L))).prodMk continuous_snd
  exact ((noisy.weight_cont i).comp continuous_fst).mul
    (((hl.comp hu).sub hl).sub (hg.mul ((h.comp hu).sub h)))

theorem blend_cont : Continuous (fun x : Msg L × Msg L => gain noisy x.2 (blend M x.1)) := by
  unfold gain Side.test
  apply Continuous.sub _ (blend_joint M)
  exact continuous_finsetSum _ fun i _ =>
    ((noisy.weight_cont i).comp continuous_snd).mul
      ((blend_joint M).comp (continuous_fst.prodMk ((noisy.post_cont i).comp continuous_snd)))

theorem uniform_blend (h : Rich M) (hp : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z u : Msg L, deep ρ z → deep ρ u →
      c ≤ gain noisy u (blend M z) := by
  let S := {u : Msg L | deep ρ u}
  have hc : IsCompact (S ×ˢ S) := (deep_closed ρ).isCompact.prod (deep_closed ρ).isCompact
  by_cases hn : (S ×ˢ S).Nonempty
  · obtain ⟨p,hm,hmin⟩ := hc.exists_isMinOn hn (blend_cont M).continuousOn
    refine ⟨gain noisy p.2 (blend M p.1),?_,?_⟩
    · exact blend_strict M h (deep_interior (z := p.1) hp hm.1)
        (deep_interior (z := p.2) hp hm.2)
    · intro z u hz hu
      exact hmin (a := (z,u)) ⟨hz,hu⟩
  exact ⟨1,zero_lt_one,fun z u hz hu => False.elim (hn ⟨(z,u),hz,hu⟩)⟩

end Ordered
end Visibility

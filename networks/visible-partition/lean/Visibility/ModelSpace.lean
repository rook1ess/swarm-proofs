module
public import Visibility.CanonicalPartitions
public import Visibility.PinStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]

abbrev Data (L : Type*) := (L → ℝ) × (L → L → ℝ)

def parameters (M : SBM L) : Data L := (M.prior.weight,M.kernel)

instance modelTopology : TopologicalSpace (SBM L) := TopologicalSpace.induced parameters inferInstance

theorem inducing : IsInducing (parameters (L := L)) := ⟨rfl⟩

theorem prior_cont (a : L) : Continuous (fun M : SBM L => M.prior.weight a) :=
  (continuous_apply a).comp inducing.continuous.fst

theorem kernel_cont (a i : L) : Continuous (fun M : SBM L => M.kernel a i) :=
  (continuous_apply i).comp ((continuous_apply a).comp inducing.continuous.snd)

theorem model_cont {X : Type*} [TopologicalSpace X] {f : X → SBM L}
    (hp : ∀ i, Continuous (fun x => (f x).prior.weight i))
    (hk : ∀ i j, Continuous (fun x => (f x).kernel i j)) : Continuous f :=
  inducing.continuous_iff.mpr ((continuous_pi hp).prodMk (continuous_pi (fun i => continuous_pi (hk i))))

variable (π : Grouping L C)

omit [Fintype C] in
theorem part_cont (c : C) (a : L) : Continuous (fun M : SBM L => M.part π c a) := by
  by_cases h : π.val a = c
  · simpa only [part,h,↓reduceIte] using prior_cont a
  · simp only [part,ite_eq_right h]; exact continuous_const

theorem coarse_cont (c : C) : Continuous (fun M : SBM L => (M.coarsePrior π).weight c) :=
  continuous_finsetSum _ (fun a _ => part_cont π c a)

theorem within_cont (c : C) (a : L) : Continuous (fun M : SBM L => (M.within π c).weight a) :=
  (part_cont π c a).div (coarse_cont π c) (fun M => (M.coarse_pos π c).ne')

theorem quotient_cont : Continuous (fun M : SBM L => M.quotient π) := by
  refine model_cont (coarse_cont π) fun i j => ?_
  exact continuous_finsetSum _ fun a _ => (within_cont π i a).mul
    (continuous_finsetSum _ fun b _ => (within_cont π j b).mul (kernel_cont a b))

omit [Fintype C] in
theorem row_cont (i : L) (c : C) : Continuous (fun M : SBM L => M.row π i c) :=
  continuous_finsetSum _ fun a _ => (part_cont π c a).mul (kernel_cont i a)

omit [Fintype C] in
theorem equitable_closed : IsClosed {M : SBM L | M.Equitable π} := by
  simp only [Equitable,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun c => isClosed_eq (row_cont π i c) (row_cont π j c)

def box (L : Type*) [Fintype L] (d b : ℝ) : Set (SBM L) :=
  {M | (∀ i, d ≤ M.prior.weight i) ∧ ∀ i j, M.kernel i j ∈ Set.Icc d b}

def feasible (L : Type*) [Fintype L] : Set (Data L) :=
  {x | (∑ i, x.1 i) = 1 ∧ ∀ i j, x.2 i j = x.2 j i}

theorem feasible_closed : IsClosed (feasible L) := by
  simp only [feasible,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp continuous_fst) continuous_const)
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))

theorem compact_box {d b : ℝ} (hd : 0 < d) : IsCompact (box L d b) := by
  let u : Data L := (fun _ => d,fun _ _ => d)
  let v : Data L := (fun _ => 1,fun _ _ => b)
  rw [inducing.isCompact_iff]
  have he : parameters '' box L d b = Set.Icc u v ∩ feasible L := by
    ext x
    constructor
    · rintro ⟨M,⟨hp,hk⟩,rfl⟩
      exact ⟨⟨⟨hp,fun i j => (hk i j).1⟩,⟨Pin.weight_le M.prior,fun i j => (hk i j).2⟩⟩,
        M.prior.total,M.symmetric⟩
    · rintro ⟨⟨⟨hp,hk⟩,⟨_,hu⟩⟩,hs,he⟩
      let M : SBM L := {
        prior := ⟨x.1,fun i => hd.le.trans (hp i),hs⟩
        full := fun i => hd.trans_le (hp i)
        kernel := x.2
        positive := fun i j => hd.trans_le (hk i j)
        symmetric := he }
      exact ⟨M,⟨hp,fun i j => ⟨hk i j,hu i j⟩⟩,rfl⟩
  rw [he]
  exact isCompact_Icc.inter_right feasible_closed

end SBM
end Visibility

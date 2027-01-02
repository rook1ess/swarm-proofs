module
public import Visibility.SideAppend

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory Real
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {t : ℝ} {x : M.Domain}

def empty (L : Type*) : Side L Unit where
  kernel _ := uniform Unit
  base := uniform Unit
  positive _ _ := by simp [uniform]
  full _ := by simp [uniform]

theorem empty_weight (u : Msg L) (y : Unit) : (empty L).weight y u = 1 := by
  simpa using (empty L).total u

theorem empty_post (u : Msg L) (y : Unit) : (empty L).posterior y u = u := by
  apply Subtype.ext
  funext a
  have h := (empty L).bayes y u a
  rw [empty_weight,one_mul] at h
  exact h.trans (by simp [empty,uniform])

theorem empty_fuse (μ : Law L) : (empty L).fuse μ = μ := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [fuse_eval _ _ f.continuous]
  simp [test,empty_weight,empty_post]

theorem empty_steady (ht : 0 ≤ t) (hx : M.Fixed t x.val) : (empty L).Steady M ht x := by
  apply Subtype.ext
  change (empty L).fuse (M.iterateBP ht x).val = _
  rw [empty_fuse,(M.iter_eq_iff ht x).mpr hx]

theorem empty_potential (ht : 0 ≤ t) (x : M.Domain) :
    (empty L).potential M t x.val = M.potential t x.val := by
  have hc : (empty L).cost = fun _ => 0 := by
    funext u
    rw [cost_formula]
    simp only [ratio,empty_weight]
    simp [empty,uniform]
  rw [potential,psi_formula _ M ht,hc,integral_zero,add_zero]
  rfl

theorem zero_mass (v : Children L 0) : M.mass 0 v = 1 := by
  simp [SBM.mass,SBM.star,M.prior.total]

theorem zero_root (v : Children L 0) : M.root 0 v = M.centre := by
  apply Subtype.ext
  funext a
  have h := M.root_weight 0 v a
  rw [zero_mass,one_mul] at h
  exact h.trans (by simp [SBM.centre,SBM.star])

theorem zero_potential (x : M.Domain) : W.potential M 0 x.val = W.cost M.centre := by
  have he (v : Children L 0) : W.node M 0 v = W.cost M.centre := by
    rw [W.node_cost,SBM.test,zero_mass,zero_root]
    simp [Λ]
  have h : W.site M 0 x.val 0 = W.cost M.centre := integral_eq_const (Eventually.of_forall he)
  rw [potential,zero_mul,sub_zero,← (W.site_sum M le_rfl x.val).tsum_eq,tsum_eq_single 0]
  · simp [pois,h]
  · intro k hk
    simp [pois,zero_pow hk]

theorem steady_compact (T : ℝ) : IsCompact
    {z : M.Band T | W.Steady M z.1.property.1 z.2} := by
  have h : Continuous (W.applySide M) :=
    Continuous.subtype_mk (W.fuse_cont.comp continuous_subtype_val)
      (fun x : M.Domain => W.fuse_prior x.property)
  exact (isClosed_eq (h.comp (M.joint_update_cont T)) continuous_snd).isCompact

theorem potential_joint (T : ℝ) :
    Continuous (fun z : M.Band T => W.potential M z.1.val z.2.val) := by
  have he (z : M.Band T) : W.potential M z.1.val z.2.val =
      M.jointValue T z + M.bpValue z.1.val z.2.val ⟨W.cost,W.cost_cont⟩ := by
    rw [potential,W.psi_decomp M z.1.property.1,SBM.jointValue,SBM.potential]
    ring
  rw [funext he]
  exact (M.joint_value_cont T).add ((M.bpValue_cont T _).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

end Side
end Visibility

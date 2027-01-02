module
public import Visibility.DominatedFixed

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

theorem cluster {I : Type*} {l : Filter I} [l.NeBot] {s : I → ℝ} {x : I → M.Domain}
    {a : M.Domain} (ht : 0 < t) (hs : Tendsto s l (𝓝 t)) (hx : Tendsto x l (𝓝 a))
    (c : ℝ) (h : ∀ᶠ i in l, M.Fixed (s i) (x i).val ∧
      M.F t + (s i - t) * c ≤ M.potential (s i) (x i).val) :
    M.Maximizes t a.val := by
  let R := t+1
  have ht' : t < R := lt_add_one _
  have hR := (ht.trans ht').le
  let p := Set.projIcc 0 R hR
  let S := {z : M.Band R | M.jointUpdate R z = z.2 ∧
    M.F t + (z.1.val - t) * c ≤ M.jointValue R z}
  have hc : IsClosed S :=
    (isClosed_eq (M.joint_update_cont R) continuous_snd).inter
      (isClosed_le (by fun_prop) (M.joint_value_cont R))
  have hp : Tendsto (fun i => (p (s i),x i)) l (𝓝 (p t,a)) :=
    ((continuous_projIcc (h := hR)).continuousAt.tendsto.comp hs).prodMk_nhds hx
  have he : (p t,a) ∈ S := by
    apply hc.mem_of_tendsto hp
    filter_upwards [h,hs.eventually (Ioo_mem_nhds ht ht')] with i hi hi'
    have hv : p (s i) = ⟨s i,hi'.1.le,hi'.2.le⟩ := Set.projIcc_of_mem _ _
    rw [hv]
    exact ⟨(M.iter_eq_iff hi'.1.le _).mpr hi.1,hi.2⟩
  rw [show p t = ⟨t,ht.le,ht'.le⟩ from Set.projIcc_of_mem _ _] at he
  have hf := (M.iter_eq_iff ht.le a).mp he.1
  have hv : M.F t + (t-t)*c ≤ M.potential t a.val := he.2
  exact ⟨hf,le_antisymm (M.fixed_le ht.le hf) (by simpa using hv)⟩

theorem max_cluster {l : Filter ℝ} [l.NeBot] {a : M.Domain} (ht : 0 < t) (hl : l ≤ 𝓝 t)
    (hx : Tendsto M.candidate l (𝓝 a)) : M.Maximizes t a.val := by
  obtain ⟨μ,hμ⟩ := M.attained ht.le
  apply M.cluster ht (tendsto_id.mono_left hl) hx (M.H μ)
  filter_upwards [hl (lt_mem_nhds ht)] with s hs
  have h := (M.candidate_spec hs).1
  exact ⟨h.1,(M.tangent_F hs ht hμ).trans_eq h.2.symm⟩

def leftU (t : ℝ) := Ultrafilter.of (𝓝[<] t)
def rightU (t : ℝ) := Ultrafilter.of (𝓝[>] t)

theorem left_lt (t : ℝ) : ∀ᶠ s in (leftU t : Filter ℝ), s < t :=
  (Ultrafilter.of_le (𝓝[<] t)) self_mem_nhdsWithin

theorem right_gt (t : ℝ) : ∀ᶠ s in (rightU t : Filter ℝ), t < s :=
  (Ultrafilter.of_le (𝓝[>] t)) self_mem_nhdsWithin

theorem left_near (t : ℝ) : (leftU t : Filter ℝ) ≤ 𝓝 t :=
  (Ultrafilter.of_le _).trans nhdsWithin_le_nhds

theorem right_near (t : ℝ) : (rightU t : Filter ℝ) ≤ 𝓝 t :=
  (Ultrafilter.of_le _).trans nhdsWithin_le_nhds

def leftLaw (t : ℝ) := ((leftU t).map M.candidate).lim
def rightLaw (t : ℝ) := ((rightU t).map M.candidate).lim

theorem left_limit (t : ℝ) : Tendsto M.candidate (leftU t : Filter ℝ) (𝓝 (M.leftLaw t)) :=
  ((leftU t).map M.candidate).le_nhds_lim

theorem right_limit (t : ℝ) : Tendsto M.candidate (rightU t : Filter ℝ) (𝓝 (M.rightLaw t)) :=
  ((rightU t).map M.candidate).le_nhds_lim

theorem left_max (ht : 0 < t) : M.Maximizes t (M.leftLaw t).val :=
  M.max_cluster ht (left_near t) (M.left_limit t)

theorem right_max (ht : 0 < t) : M.Maximizes t (M.rightLaw t).val :=
  M.max_cluster ht (right_near t) (M.right_limit t)

theorem left_le (ht : 0 < t) {a : M.Domain} (ha : M.Maximizes t a.val) : M.leftLaw t ≤ a := by
  apply le_of_tendsto (M.left_limit t)
  filter_upwards [left_lt t,left_near t (lt_mem_nhds ht)] with s hs hs'
  exact (M.candidate_spec hs').2 _ hs _ ha

theorem left_least (ht : 0 < t) (ν : Law L) (hν : M.Maximizes t ν) :
    Astra.Refines (M.leftLaw t).val ν :=
  M.left_le ht (a := ⟨ν,hν.1.1⟩) hν

theorem right_top (ht : 0 < t) : M.Top t (M.rightLaw t).val := by
  obtain ⟨μ,hμ⟩ := M.top_exists ht.le
  refine ⟨M.right_max ht,le_antisymm (M.le_topH ht.le (M.right_max ht)) ?_⟩
  rw [← hμ.2]
  have hl : Tendsto (fun s => M.H (M.candidate s).val) (rightU t : Filter ℝ)
      (𝓝 (M.H (M.rightLaw t).val)) :=
    M.H_cont.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp (M.right_limit t))
  apply ge_of_tendsto hl
  filter_upwards [right_gt t] with s hs
  have he := M.slope_bounds ht hs hμ.1 (M.candidate_spec (ht.trans hs)).1
  exact he.1.trans he.2

theorem left_unique (ht : 0 < t) : ∃! r, Coarsest (M.byValue t) r :=
  M.left_of_least ht (M.left_max ht) (M.left_least ht)

end SBM
end Visibility

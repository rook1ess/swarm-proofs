module

public import Astra.SampleContraction
public import Astra.SiteSwap
public import Astra.MarkRow

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L : Type} [Fintype L]

theorem common_of_dominate (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    (q : FiniteLaw L) (Q : L → FiniteLaw L)
    (h : ∀ i j, δ*q.weight j ≤ (Q i).weight j) :
    ∃ R : L → FiniteLaw L, ∀ i j, (Q i).weight j =
      δ*q.weight j + (1-δ)*(R i).weight j := by
  have hd := sub_pos.mpr hδ.2
  refine ⟨fun i => ⟨fun j => ((Q i).weight j-δ*q.weight j)/(1-δ),
    fun j => div_nonneg (sub_nonneg.mpr (h i j)) hd.le,?_⟩,?_⟩
  · rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,total,total,mul_one,div_self hd.ne']
  · intro i j
    simp only [mul_div_cancel₀ _ hd.ne',add_sub_cancel]

namespace Sym
variable [Nontrivial L] (S : Sym L)

def share := S.lower/S.upper

theorem share_range : S.share ∈ Set.Ioo (0:ℝ) 1 := by
  have hh := one_pos.trans_le S.upper_ge
  refine ⟨div_pos S.lower_pos hh,(div_lt_one hh).mpr ?_⟩
  unfold lower; linarith [S.hr.1,S.upper_ge]

theorem link_lower (x u : Msg L) : S.lower ≤ S.link x u := by
  rw [link_rows]
  exact ((x.dist.expect_const _).symm.le.trans
    (x.dist.expect_mono fun i => S.row_lower i u))

variable [DecidableEq L]

omit [Nontrivial L] in
theorem channel_child (x u : Msg L) (a : L) :
    (S.revise x u).val a =
      ((S.revise u x).dist.output (fun i => (S.revise x (vertex i)).dist)).weight a := by
  change _ = ∑ i, (S.revise u x).val i * (S.revise x (vertex i)).val a
  apply mul_left_cancel₀ (S.link_pos x u).ne'
  rw [revise_weight,link_comm,Finset.mul_sum,← S.row_linear,linearTest,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : S.row a (vertex i) = W S.r a i := by simp [row,W,C,vertex,eq_comm]
  have hz : S.link x (vertex i) = S.row i x := by rw [link_comm,vertex_link]
  rw [← mul_assoc (S.link u x),revise_weight,← hz,mul_assoc (u.val i),revise_weight,he]
  ring

theorem channel_minor (x : Msg L) (i a : L) :
    S.share*x.val a ≤ (S.revise x (vertex i)).val a := by
  apply le_of_mul_le_mul_left _ (S.link_pos x (vertex i))
  rw [revise_weight,← mul_assoc,mul_comm (x.val a)]
  apply mul_le_mul_of_nonneg_right _ (x.property.1 _)
  exact (mul_le_mul_of_nonneg_right (S.link_upper _ _) S.share_range.1.le).trans
    ((mul_div_cancel₀ _ (one_pos.trans_le S.upper_ge).ne').le.trans (S.row_lower _ _))

theorem child_channel (x : Msg L) : ∃ T : Msg L → Msg L, ∃ Q : L → FiniteLaw L,
    CommonPart T S.share x.dist Q ∧ ∀ u, S.revise x u = T (S.revise u x) := by
  let P i := (S.revise x (vertex i)).dist
  let T (v : Msg L) := (v.dist.output P).message
  obtain ⟨Q,hQ⟩ := common_of_dominate S.share ⟨S.share_range.1.le,S.share_range.2⟩
    x.dist P (S.channel_minor x)
  refine ⟨T,Q,⟨⟨S.share_range.1.le,S.share_range.2.le⟩,?_,?_⟩,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    exact continuous_finsetSum _ fun i _ => (coord_cont i).mul continuous_const
  · intro u f
    change (u.dist.output P).expect f = _
    rw [output_expect,output_expect]
    have he (i) : (P i).expect f =
        S.share*x.dist.expect f + (1-S.share)*(Q i).expect f := by
      simp only [expect,hQ,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    simp only [he,expect_add,expect_const,expect_mul_left]
  · exact fun u => Subtype.ext (funext (S.channel_child x u))

end Sym
end Astra

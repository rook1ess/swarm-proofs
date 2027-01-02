module

public import Astra.UniformKS

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

variable (L) in
def denseCandidates : Set ℝ := {v : ℝ | ∃ S : Sym L, S.r ≤ 1/2 ∧ S.upperFactor*S.normalized = v}

variable (L) in
def denseConstant := sInf (denseCandidates L)

omit [DecidableEq L] in
theorem dense_nonempty : (denseCandidates L).Nonempty :=
  ⟨_,⟨1/2,by constructor <;> norm_num⟩,le_rfl,rfl⟩

theorem dense_bdd : BddBelow (denseCandidates L) := by
  refine ⟨0,?_⟩
  rintro _ ⟨T,_,rfl⟩
  exact (mul_pos T.upperFactor_pos T.normalized_pos).le

theorem dense_interval (hs : S.r ≤ 1/2) :
    S.lowerFactor*S.normalized ≤ denseConstant L ∧ denseConstant L ≤ S.upperFactor*S.normalized := by
  refine ⟨le_csInf dense_nonempty ?_,csInf_le dense_bdd ⟨S,hs,rfl⟩⟩
  rintro _ ⟨T,ht,rfl⟩
  rcases le_or_gt S.lowerFactor 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h S.normalized_pos.le).trans
      (mul_pos T.upperFactor_pos T.normalized_pos).le
  exact T.normalized_order S ht hs h

theorem dense_approx (hq : 5 ≤ Fintype.card L) (hs : S.r ≤ 1/2) :
    |S.normalized-denseConstant L| ≤ 8*qreal L*S.r := by
  obtain ⟨hl,hu⟩ := S.dense_interval hs
  unfold lowerFactor at hl
  unfold upperFactor at hu
  have hi : S.normalized < 1 := S.strict_KS hq
  have hb := mul_le_mul_of_nonneg_left hi.le (mul_pos S.hr.1 (qpos L)).le
  exact abs_le.mpr ⟨by linarith only [hu,hb],by linarith only [hl,hb]⟩

theorem dense_constant_pos : 0 < denseConstant L := by
  have hq := qpos L
  obtain ⟨r,hr,he⟩ := exists_between (show 0 < min (1/2:ℝ) (1/(8*qreal L)) by positivity)
  rw [lt_min_iff] at he
  let T : Sym L := ⟨r,hr,by linarith [he.1]⟩
  have hl : 0 < T.lowerFactor := by
    change 0 < 1-8*(r*qreal L)
    linarith only [(lt_div_iff₀ (by positivity)).mp he.2]
  exact (mul_pos hl T.normalized_pos).trans_le (T.dense_interval he.1.le).1

theorem dense_constant_lt (hq : 5 ≤ Fintype.card L) : denseConstant L < 1 := by
  obtain ⟨η,hη,h⟩ := uniform_ks hq
  have hp := qpos L
  obtain ⟨r,hr,he⟩ := exists_between (show 0 < min (1/2:ℝ)
    (min ((1/(32*(2+qreal L/2)))/qreal L) (η/(8*qreal L))) by positivity)
  simp only [lt_min_iff] at he
  let T : Sym L := ⟨r,hr,by linarith [he.1]⟩
  have hu := h T ((lt_div_iff₀ hp).mp he.2.1).le
  have hd := (abs_le.mp (T.dense_approx hq he.1.le)).1
  have hh : T.r*(8*qreal L) < η := (lt_div_iff₀ (by positivity)).mp he.2.2
  linarith only [hu,hd,hh]

end Astra.Sym

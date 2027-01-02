module

public import Astra.DensityConstant

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

variable (L) in
def denseOutputs (τ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ T : Sym L, T.r ≤ 1/2 ∧ T.F (τ/(T.upperFactor*T.r^2)) = v}

variable (L) in
def denseValue (τ : ℝ) := sSup (denseOutputs L τ)

omit [DecidableEq L] in
theorem dense_outputs_nonempty (τ : ℝ) : (denseOutputs L τ).Nonempty :=
  ⟨_,⟨1/2,by constructor <;> norm_num⟩,le_rfl,rfl⟩

theorem dense_outputs_bound (ht : 0 < t) (hs : S.r ≤ 1/2) (hl : 0 < S.lowerFactor)
    {v : ℝ} (hv : v ∈ denseOutputs L t) : v ≤ S.F (t/(S.lowerFactor*S.r^2)) := by
  obtain ⟨T,hh,rfl⟩ := hv
  have hp := mul_pos T.upperFactor_pos (pow_pos T.hr.1 2)
  have hq := mul_pos hl (pow_pos S.hr.1 2)
  apply T.dense_value_order S hh hs (div_pos ht hp) (div_pos ht hq)
  rw [mul_comm (_ / _) (T.r^2),← mul_assoc,mul_div_cancel₀ _ hp.ne',
    mul_comm (_ / _) (S.r^2),← mul_assoc,mul_div_cancel₀ _ hq.ne']

omit [DecidableEq L] in
theorem small_reference : ∃ T : Sym L, T.r ≤ 1/2 ∧ 1/2 ≤ T.lowerFactor := by
  have hq := qpos L
  obtain ⟨r,hr,he⟩ := exists_between (show 0 < min (1/2:ℝ) (1/(16*qreal L)) by positivity)
  rw [lt_min_iff] at he
  refine ⟨⟨r,hr,by linarith [he.1]⟩,he.1.le,?_⟩
  change 1/2 ≤ 1-8*(r*qreal L)
  linarith only [(lt_div_iff₀ (by positivity)).mp he.2]

theorem dense_outputs_bdd (ht : 0 < t) : BddAbove (denseOutputs L t) := by
  obtain ⟨T,hh,hl⟩ := small_reference (L := L)
  exact ⟨_,fun _ hv => T.dense_outputs_bound ht hh (by linarith) hv⟩

theorem dense_value_lower (ht : 0 < t) (hs : S.r ≤ 1/2) :
    S.F (t/(S.upperFactor*S.r^2)) ≤ denseValue L t :=
  le_csSup (dense_outputs_bdd ht) ⟨S,hs,rfl⟩

theorem dense_value_upper (ht : 0 < t) (hs : S.r ≤ 1/2) (hl : 0 < S.lowerFactor) :
    denseValue L t ≤ S.F (t/(S.lowerFactor*S.r^2)) :=
  csSup_le (dense_outputs_nonempty _) (fun _ => S.dense_outputs_bound ht hs hl)

theorem dense_positive (ht : 0 < t) : 0 < denseValue L t ↔ denseConstant L < t := by
  constructor
  · intro hh
    obtain ⟨_,⟨T,hs,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (dense_outputs_nonempty t (L := L)) hh
    have hp := mul_pos T.upperFactor_pos (pow_pos T.hr.1 2)
    have hu := (lt_div_iff₀ hp).mp ((T.positive_iff (div_pos ht hp)).mp hv)
    apply (T.dense_interval hs).2.trans_lt
    unfold normalized
    linarith only [hu]
  intro hh
  obtain ⟨_,⟨T,hs,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (dense_nonempty (L := L)) hh
  have hp := mul_pos T.upperFactor_pos (pow_pos T.hr.1 2)
  apply lt_of_lt_of_le _ (T.dense_value_lower ht hs)
  apply (T.positive_iff (div_pos ht hp)).mpr
  rw [lt_div_iff₀ hp]
  unfold normalized at hv
  linarith only [hv]

end Astra.Sym

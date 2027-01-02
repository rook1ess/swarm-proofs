module

public import Astra.PeakTime
public import Astra.EighthRoot

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def riskLimit (S : Sym L) := 1+3*S.riskCap

def stress (S : Sym L) (T C : ℝ) := guardCost S T+4+2*gapCost S.markBound+C

omit [DecidableEq L] [Nontrivial L] in
theorem limit_one (S : Sym L) : 1 ≤ riskLimit S := by
  unfold riskLimit; linarith [S.riskCap_pos]

omit [DecidableEq L] in
theorem gapCost_pos (S : Sym L) : 0 < gapCost S.markBound := by
  have := S.markBound_pos
  unfold gapCost
  positivity

omit [DecidableEq L] in
theorem stress_pos (S : Sym L) (hT : 0 ≤ T) (hC : 0 ≤ C) : 0 < stress S T C := by
  have := guard_pos S hT
  have := gapCost_pos S
  unfold stress
  positivity

namespace Peak
variable (h : Peak a x m T R K j t)
include h

theorem first : 1/R ≤ h.total := by
  unfold total
  linarith only [h.err_range.1,h.avg_range.1]

theorem total_pos : 0 < h.total := (one_div_pos.mpr h.positive).trans_le h.first

theorem normalized :
    ∃ w : ℝ, w ∈ Set.Ioc (0:ℝ) 1 ∧ h.total = riskLimit S*w^8 := by
  apply Ramp.normalize h.total_pos
  unfold total riskLimit
  linarith only [h.err_range.2,h.avg_range.2,(div_le_one h.positive).mpr h.root]

theorem energy (hK : startCost S T ≤ K) (hc : S.MarkedEstimate (room T) C)
    (hC : 0 ≤ C) :
    K/R+h.J+h.Q+x.tiltAt T t j ≤ stress S T C*h.total := by
  have he := h.time_bound hK hc hC
  have hh := mul_le_mul_of_nonneg_left h.inverse (guard_pos S h.scale.horizon).le
  have ht := mul_le_mul_of_nonneg_left h.first (guard_pos S h.scale.horizon).le
  have hg := mul_le_mul_of_nonneg_left h.first (gapCost_pos S).le
  have hf : h.err+h.avgErr ≤ h.total := by
    unfold total
    linarith only [one_div_pos.mpr h.positive]
  unfold Q slack stress
  simp only [div_eq_mul_inv] at he hh ht hg ⊢
  have hu := h.inverse.trans h.first
  have hv := h.first
  simp only [div_eq_mul_inv] at hu hv
  linarith only [he,hh,ht,hg,hu,hv,mul_le_mul_of_nonneg_left hf hC]

theorem expenditure (k : ℕ) (hk : 0 < k) (hj : 100*k ≤ j) :
    h.total ≤ 1/R + Width.cost R (S.varianceCost (room T)) k (a.gradient x h.small) (2*j)
      +2*av m (fun z => Width.cost R (S.varianceCost (room T)) k
        (a.flip.gradient x h.small) (index m j z)) := by
  have ha := a.point_bill x h.small h.built h.scale.square (i := 2*j) (j := 2*j)
    ⟨le_rfl,Nat.le_succ _⟩ hk (by omega) (h.region _ (by omega))
  unfold total
  refine add_le_add (add_le_add le_rfl ha) ?_
  unfold avgErr outlay av
  rw [← expect_mul_left]
  apply expect_mono
  intro z
  have hi := index_bounds m j z.property
  have hl := hi.1
  have hu := hi.2
  let i := index m j z.val
  have hp (l : ℕ) (h₁ : i ≤ l) (h₂ : l ≤ i+1) :=
    a.flip.point_bill x h.small h.built h.scale.square (i := l) (j := i)
      ⟨h₁,h₂⟩ hk (by unfold i; omega) (h.region _ (by unfold i at h₂; omega))
  rw [two_mul]
  exact add_le_add (hp i le_rfl (Nat.le_succ _)) (hp (i+1) (Nat.le_succ _) le_rfl)

end Peak
end Astra.Comp.Side

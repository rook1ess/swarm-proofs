module
public import Visibility.WalkRows

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}

variable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
  {a z : Msg L} {l h : ℝ}


theorem attach_mix (z u : Msg L) (x : L → ℝ) :
    M.link z u * mix x (attach M z u) = ∑ i, (z.val i * x i) * M.field i u := by
  rw [mix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,attach_join M z u i,mul_right_comm]

include hw in
theorem attach_minorant (z u : Msg L) (hx : ∀ i, 0 ≤ x i) :
    d * mix x z ≤ M.link z u * mix x (attach M z u) ∧
      M.link z u * mix x (attach M z u) ≤ b * mix x z := by
  rw [attach_mix,mul_comm d,mul_comm b,mix,Finset.sum_mul,Finset.sum_mul]
  have h (i : L) := mul_nonneg (z.property.1 i) (hx i)
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (column_box M hw u i).1 (h i), Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (column_box M hw u i).2 (h i)⟩

theorem mix_minus (x y : L → ℝ) (z : Msg L) (l : ℝ) :
    mix (fun i => x i - l*y i) z = mix x z - l*mix y z := by
  simp only [mix,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm l]

include hd hw in
theorem ratio_lower (hy : ∀ i, 0 < y i) (hl : ∀ i, l ≤ x i/y i) (z u : Msg L) :
    l + d/b*(quotient x y z-l) ≤ quotient x y (attach M z u) := by
  have ha (i : L) := sub_nonneg.mpr ((le_div_iff₀ (hy i)).mp (hl i))
  have h₁ := (attach_minorant M hw z u ha).1
  rw [mix_minus,mix_minus] at h₁
  have h₂ := (attach_minorant M hw z u (fun i => (hy i).le)).2
  have h₃ (v : Msg L) : 0 ≤ quotient x y v - l := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (mix_pos hy v)).mpr
    apply sub_nonneg.mp
    rw [← mix_minus]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (v.property.1 _) (ha i)
  obtain ⟨i,_⟩ := SBM.some_pos u
  have hb := hd.trans_le ((column_box M hw u i).1.trans (column_box M hw u i).2)
  rw [add_comm,← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ hb]
  apply le_of_mul_le_mul_right _ (mix_pos hy z)
  calc
    _ = d * (mix x z - l*mix y z) := by rw [mul_assoc,sub_mul,quotient_mass hy]
    _ ≤ _ := h₁
    _ = M.link z u * mix y (attach M z u) * (quotient x y (attach M z u) - l) := by
      rw [mul_assoc,mul_comm (mix y _),sub_mul,quotient_mass hy]
    _ ≤ b * mix y z * (quotient x y (attach M z u) - l) :=
      mul_le_mul_of_nonneg_right h₂ (h₃ _)
    _ = _ := by ring

end Walk
end Visibility

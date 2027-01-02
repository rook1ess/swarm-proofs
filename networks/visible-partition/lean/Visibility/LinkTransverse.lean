module
public import Visibility.EntropyPerspective

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}


theorem link_transverse (w z u : Msg L) :
    |M.link w u-mass M u/mass M z*M.link w z| ≤ gapSize M z u := by
  have he : M.link w u-mass M u/mass M z*M.link w z =
      ∑ i, w.val i * along M z u i := by
    simp only [SBM.link,along,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    simp only [mul_left_comm (mass M u / mass M z)]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, w.val i * gapSize M z u := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (w.property.1 i)]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by
        rw [sq_abs]
        exact Finset.single_le_sum (f := fun j => along M z u j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))) (w.property.1 i)
    _ = _ := by rw [← Finset.sum_mul,w.property.2,one_mul]

theorem scaled_ratio (hd : 0 < d) {c r : ℝ} (hc : c ∈ Set.Icc d b)
    (hr : r ∈ Set.Icc d b) {x w z : Msg L} (he : c*M.link x z = r*M.link w z)
    (u : Msg L) :
    |c*M.link x u-r*M.link w u| ≤ 2*b*gapSize M z u := by
  let p := mass M u/mass M z
  have h : c*M.link x u-r*M.link w u =
      c*(M.link x u-p*M.link x z)-r*(M.link w u-p*M.link w z) := by
    rw [mul_sub,mul_sub,mul_left_comm c p,he,mul_left_comm r p]
    ring
  rw [h]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (hd.trans_le hc.1),abs_of_pos (hd.trans_le hr.1)]
  have hb := (hd.trans_le hc.1).le.trans hc.2
  exact (add_le_add
    (mul_le_mul hc.2 (link_transverse M x z u) (abs_nonneg _) hb)
    (mul_le_mul hr.2 (link_transverse M w z u) (abs_nonneg _) hb)).trans_eq (by ring)

def branchCost (d b q : ℝ) := (2*b)^2/(d*d)*(q*b)

theorem scaled_upper (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    {c r : ℝ} (hc : c ∈ Set.Icc d b) (hr : r ∈ Set.Icc d b)
    {x w z : Msg L} (he : c*M.link x z = r*M.link w z) (u : Msg L) :
    (c*M.link x u-r*M.link w u)^2/(r*M.link w u) ≤
      branchCost d b (Fintype.card L)*projRem M z u := by
  have h₁ : d ≤ M.link w u := by
    rw [← column_link]
    exact (range_mean (column_box M hw w) u).1
  have h₂ : mass M u ≤ (Fintype.card L:ℝ)*b := by
    calc
      _ ≤ ∑ _i : L, b := Finset.sum_le_sum fun i _ => (column_box M hw u i).2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he' := pow_le_pow_left₀ (abs_nonneg _) (scaled_ratio M hd hc hr he u) 2
  rw [sq_abs,mul_pow] at he'
  apply (div_le_div₀ (by positivity) he' (mul_pos hd hd)
    (mul_le_mul hr.1 h₁ hd.le (hd.trans_le hr.1).le)).trans
  rw [branchCost,mul_assoc _ (_*b)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (proj_nonneg M z u)
  rw [projRem,mul_div_cancel₀ _ (mass_pos M u).ne'] at h₃
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

end Ordered
end Visibility

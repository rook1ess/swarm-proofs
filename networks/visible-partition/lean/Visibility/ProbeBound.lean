module
public import Visibility.WeakBit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Astra.Binary
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {b : ℝ}

theorem link_bound (hu : ∀ a i, M.kernel a i ≤ b) (u v : Msg L) :
    M.link u v ≤ b := by
  calc
    _ ≤ ∑ a, u.val a * b := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (M.field_upper hu a v) (u.property.1 a)
    _ = b := by rw [← Finset.sum_mul,u.property.2,one_mul]

theorem probe_range (hu : ∀ a i, M.kernel a i ≤ b) (μ : Law L) (v : Msg L) :
    M.probe μ v ∈ Set.Icc (0:ℝ) ((b+1)^2) := by
  refine ⟨integral_nonneg fun u => Λ_nonneg (M.link_pos v u),?_⟩
  have hh (u : Msg L) : Λ (M.link v u) ≤ (b+1)^2 := by
    apply (Λ_upper (M.link_pos v u)).trans
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    have hp := M.link_pos v u
    have he := M.link_bound hu v u
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (integral_mono (compact_int (M.log_link_cont v)) (integrable_const _) hh).trans_eq
    (by simp)

end SBM

namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
    {η b t : ℝ} (sm : Small η b) (hu : ∀ a i, M.kernel a i ≤ b)

theorem bit_range (u v : Msg L) :
    (bit M sm hu v).cost u - η*Λ (M.link v u) ∈ Set.Icc (0:ℝ) (2*η^2*(b+1)^2) := by
  rw [cost,bit_prob,M.link_comm v u]
  exact bit_cost sm (M.link_pos _ _) (M.link_bound hu _ _)

theorem bit_integral (μ : Law L) (v : Msg L) :
    (∫ u, (bit M sm hu v).cost u ∂μ.toMeasure) - η * M.probe μ v ∈
      Set.Icc (0:ℝ) (2*η^2*(b+1)^2) := by
  have h₁ := compact_int (μ := μ.toMeasure) (bit M sm hu v).cost_cont
  have h₂ := (compact_int (μ := μ.toMeasure) (M.log_link_cont v)).const_mul η
  rw [SBM.probe,← integral_const_mul,← integral_sub h₁ h₂]
  refine ⟨integral_nonneg fun u => (bit_range M sm hu u v).1,?_⟩
  exact (integral_mono (h₁.sub h₂) (integrable_const _)
    (fun u => (bit_range M sm hu u v).2)).trans_eq (by simp)

theorem gain_bit (ht : 0 ≤ t) {x : M.Domain} (hx : W.Steady M ht x) (v : Msg L) :
    ∃ y : M.Domain, (W.append (bit M sm hu v)).Steady M ht y ∧
      W.potential M t x.val + η * M.probe x.val v ≤
        (W.append (bit M sm hu v)).potential M t y.val := by
  obtain ⟨y,hy,h⟩ := W.steady_append (bit M sm hu v) M ht hx
  exact ⟨y,hy,(add_le_add le_rfl (sub_nonneg.mp (bit_integral M sm hu x.val v).1)).trans h⟩

end Side
end Visibility

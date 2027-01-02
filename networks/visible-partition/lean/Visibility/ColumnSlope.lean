module
public import Visibility.MeanOrder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary
variable {L Y Z A : Type*} [Fintype L] [Fintype Y] [Fintype Z] [Fintype A]
    (W : Side L Y) (V : Side L Z) {n : ℕ}

def swap_column (N : Side (Labels n L) A) :
    (((W.column n).append N).append (V.column n)).Iso
      (((W.append V).column n).append N) :=
  (Iso.assoc (W.column n) N (V.column n)).trans
    (((Iso.refl _).prod (Iso.comm N (V.column n))).trans
    ((Iso.assoc _ _ _).symm.trans ((W.column_append V n).prod (Iso.refl _))))

variable [DecidableEq L] [NeZero n] (M : SBM L) {t b : ℝ} (m : ℕ)

theorem observe_scale (c : ℝ) (F : Eval (Labels n L)) :
    W.observe M t m (fun Q => c*F Q) = c * W.observe M t m F := by
  have he : condition (M.channel t) (fun Q => c*F Q) =
      fun P => c * condition (M.channel t) F P := funext fun _ => expect_mul_left _ _ _
  rw [observe,he,Pin.sample_mul]
  rfl

theorem observe_sub (F G : Eval (Labels n L)) :
    W.observe M t m (fun Q => F Q - G Q) = W.observe M t m F - W.observe M t m G := by
  unfold observe sample condition
  simp only [expect_sub,pins_sub]

theorem observe_add (F G : Eval (Labels n L)) :
    W.observe M t m (fun Q => F Q + G Q) = W.observe M t m F + W.observe M t m G := by
  unfold observe sample condition
  simp only [expect_add,pins_add]

theorem density_increment (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    (W.append V).density M t m n - W.density M t m n =
      W.observe M t m (V.column n).info / n := by
  let N := M.network sm hu
  let A := (W.column n).append N
  have he : (W.append V).graphPrice M t =
      fun Q => A.info Q + condition A.kernel (V.column n).info Q := by
    rw [graphPrice_eq _ M sm hu]
    exact funext fun Q => ((W.swap_column V N).info_eq Q).symm.trans (A.append_info _ Q)
  rw [density,density,he,W.graphPrice_eq M sm hu,pins_add,
    W.observe_eq M sm hu,sample,condition_pins,← sub_div]
  unfold A N
  rw [add_sub_cancel_left]

variable [NeZero m]

theorem observe_const (a : ℝ) : W.observe M (n := n) t m (fun _ => a) = a := by
  unfold observe sample condition
  simp only [expect_const,pins_const _ _ _ _ (Nat.pos_of_ne_zero (NeZero.ne m))]

theorem two_costs (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    (W.append V).density M t m n - W.density M t m n ∈
      Set.Icc (V.average (W.meanLaw M t m n)) (V.average ((W.append V).meanLaw M t m n)) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [W.density_increment V M m sm hu,W.mean_average,(W.append V).mean_average,observe_append]
  constructor
  · rw [le_div_iff₀ hn,mul_comm,← observe_scale]
    exact W.observe_mono M t m n fun P => V.column_lower P
  · rw [div_le_iff₀ hn,mul_comm,← observe_scale]
    exact W.observe_mono M t m n fun P => V.column_upper P

theorem bit_bracket {η : ℝ} (sm : Small (t/n) b) (se : Small η b)
    (hu : ∀ a i, M.kernel a i ≤ b) (v : Msg L) :
    let U := W.append (bit M se hu v)
    U.density M t m n - W.density M t m n ∈
      Set.Icc (η*M.probe (W.meanLaw M t m n) v)
        (η*M.probe (U.meanLaw M t m n) v + 2*η^2*(b+1)^2) := by
  intro U
  have h := W.two_costs (bit M se hu v) M m sm hu
  exact ⟨(sub_nonneg.mp (bit_integral M se hu _ v).1).trans h.1,
    h.2.trans (sub_le_iff_le_add'.mp (bit_integral M se hu _ v).2)⟩

end Side
end Visibility

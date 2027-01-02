module
public import Visibility.BirthBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Real Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t T b ε : ℝ}

theorem cavity_mono (ht : 0 ≤ t) (h : t ≤ T) (hb : 0 ≤ b) (q m n : ℕ) :
    cavityError t b q m n ≤ cavityError T b q m n := by
  unfold cavityError
  gcongr

/-- At every bounded positive density, a conditional observation of a fresh
vertex agrees with applying BP to the empirical history. First n, then m.
The old channel may depend arbitrarily on n, m and the chosen density. -/
theorem root_limit (hT : 0 < T) (f : C(Msg L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type} [Fintype Y] (K : Labels n L → FiniteLaw Y),
        sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
          (fun Q => |M.rootTest t f Q - M.bpValue t (emp Q) f|) ≤ ε := by
  obtain ⟨b₀,hb₀,hu₀⟩ := M.bound
  let b := max 1 b₀
  have hb : 1 ≤ b := le_max_left _ _
  have hb' := zero_lt_one.trans_le hb
  have hu (a d) : M.kernel a d ≤ b := (hu₀ _ _).trans (le_max_right _ _)
  let δ := ε / 2 / exp (T*b)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,hl⟩ := uniform_penalty f hδ
  let A := (‖f‖+2*C) * exp (T*4*b)
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),
    cavityError_small T b (Fintype.card L) (show 0 < ε / 2 / A by positivity)] with m hm he
  filter_upwards [small_eventually hT hb,he] with n hn hsmall
  intro _ t ht Y _ K
  have sm := hn.2.reduce (div_pos ht.1 hn.1)
    (div_le_div_of_nonneg_right ht.2 hn.1.le)
  apply (M.birth_bp sm hu hm K f hC.le hδ.le hl).trans
  rw [← mul_assoc]
  apply le_trans _ (add_halves ε).le
  apply add_le_add
  · have ht' := ht.1
    have he' := ht.2
    have ha' : (‖f‖+2*C) * exp (t*4*b) ≤ A := by unfold A; gcongr
    apply (mul_le_mul ha' (cavity_mono ht.1.le ht.2 hb'.le _ _ _)
      (cavityError_nonneg ht.1.le hb'.le _ _ _) ha.le).trans
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hsmall
  · rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht.2 hb'.le)) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (exp_pos _).ne'

end SBM
end Visibility

module
public import Visibility.FieldInduction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary
variable {L : Type*} [Fintype L] {Y : Type} [Fintype Y] (W : Side L Y) (M : SBM L)
  {t T b ε : ℝ} {n : ℕ}

/-- Ordinary relative entropy per vertex for graph and independent
single-vertex observations. -/
def observedKL (t : ℝ) (n : ℕ) := W.graphPrice M t (M.iid n) / n

theorem observed_lower (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, ∀ ht : 0 < t, t ≤ T → ∀ x : M.Domain,
      W.Steady M ht.le x → W.potential M t x.val ≤ W.observedKL M t n + ε := by
  classical
  let c := ε/3/(1+T)
  have hc : 0 < c := by unfold c; positivity
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨Z,inst,⟨P⟩⟩ := FieldParameters.exists_params M hT hc
  have ha := tendsto_natCast_atTop_atTop.const_div_atTop ((P.m:ℝ)*Fintype.card L)
  filter_upwards [P.field_lower W hT hc h₃,P.slope,ha.eventually_lt_const h₃,
    eventually_gt_atTop (0:ℕ)] with n hh hs hn hp t ht htT x hx
  have : NeZero n := ⟨hp.ne'⟩
  have sm := (hs t ht htT).1
  let A := W.data M sm (fun a i => (P.box a i).2)
  have hg : W.density M t P.m n - W.observedKL M t n ≤ ε/3 := by
    rw [density,observedKL,W.graphPrice_eq M sm (fun a i => (P.box a i).2),← sub_div]
    exact (div_le_div_of_nonneg_right
      (Pin.cost A.kernel A.base (M.iid n) (uniform (Fin n)) (SBM.labelsAt n)
        A.positive A.full P.hm).2 (Nat.cast_nonneg _)).trans hn.le
  have hu : c*(1+t) ≤ ε/3 := (mul_le_mul_of_nonneg_left (add_le_add le_rfl htT) hc.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : 1+T ≠ 0))
  linarith [hh t ht htT x hx]

omit [Fintype L] in
theorem empty_channel (x : Labels n L) (y : Fin n → Unit) :
    (((empty L).column n).kernel x).weight y = 1 := by
  change (∏ i, ((empty L).kernel (x i)).weight (y i)) = 1
  simp [empty,uniform]

theorem empty_output (P : FiniteLaw (Labels n L)) (y : Fin n → Unit) :
    (P.output ((empty L).column n).kernel).weight y = 1 := by
  change P.expect (fun x => (((empty L).column n).kernel x).weight y) = _
  simp only [empty_channel,expect_const]

theorem empty_info (P : FiniteLaw (Labels n L)) : ((empty L).column n).info P = 0 := by
  have h (y : Fin n → Unit) : ((empty L).column n).base.weight y = 1 := by
    change (∏ i, (empty L).base.weight (y i)) = _
    simp [empty,uniform]
  simp only [info,price,KL,h,empty_output,div_one,Real.log_one,expect_const]

theorem empty_eval (P : FiniteLaw (Labels n L)) (F : Eval (Labels n L)) :
    condition ((empty L).column n).kernel F P = F P := by
  have he (y : Fin n → Unit) : P.posterior ((empty L).column n).kernel y = P := by
    apply weights_ext
    intro x
    simpa only [empty_output,one_mul,empty_channel,mul_one] using
      P.bayes ((empty L).column n).kernel x y
  simp only [condition,he,expect_const]

theorem empty_entropy (t : ℝ) (n : ℕ) : (empty L).observedKL M t n = M.entropy n t := by
  rw [observedKL,graphPrice,empty_info,zero_add,empty_eval]
  rfl

end Side

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {T ε : ℝ}

/-- A single size threshold works on the entire bounded positive ray. -/
theorem entropy_lower (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Ioc 0 T, M.F t ≤ M.entropy n t + ε := by
  filter_upwards [(Side.empty L).observed_lower M hT hε] with n hn t ht
  have hx := M.left_max ht.1
  have h := hn t ht.1 ht.2 (M.leftLaw t) (Side.empty_steady M ht.1.le hx.1)
  rwa [Side.empty_potential M ht.1.le,hx.2,Side.empty_entropy] at h

end SBM
end Visibility

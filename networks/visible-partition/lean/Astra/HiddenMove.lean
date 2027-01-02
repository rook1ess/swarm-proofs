module

public import Astra.RootView

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw Signal

namespace FiniteLaw
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : FiniteLaw X) (q : FiniteLaw Z) (Q : Z → X → FiniteLaw Y)

def tagged (x : X) := q.bind fun z => Q z x

theorem tagged_after (F : FiniteLaw X → ℝ) :
    p.after (tagged q Q) F = q.expect (fun z => p.after (Q z) F) := by
  have he z y : (p.output (tagged q Q)).weight (z,y) =
      q.weight z*(p.output (Q z)).weight y := p.expect_mul_left _ _
  unfold after expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc,← he]
  by_cases h : (p.output (tagged q Q)).weight (z,y) = 0
  · rw [h,zero_mul,zero_mul]
  have hv : p.posterior (tagged q Q) (z,y) = p.posterior (Q z) y := by
    apply ext_weight; intro x
    apply mul_left_cancel₀ h
    rw [bayes,he,mul_assoc,bayes]
    change _ * (q.weight z * _) = _
    ring
  simp only [hv]

theorem hide_le {F : FiniteLaw X → ℝ} (hF : HasSupport F) :
    p.after (fun x => q.output fun z => Q z x) F ≤ q.expect (fun z => p.after (Q z) F) := by
  classical
  rw [← tagged_after]
  apply p.after_garble _ hF
  refine ⟨deterministic Prod.snd,fun x => ext_weight fun y => ?_⟩
  change q.expect (fun z => (Q z x).weight y) = (tagged q Q x).expect _
  rw [tagged,expect_bind]
  apply q.expect_congr
  intro z
  simp [deterministic,expect]

end FiniteLaw

variable {L Y : Type} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype Y]
    {n : ℕ} [NeZero n] {i : Fin n} {p : FiniteLaw (Labels n L)} {K : Labels n L → FiniteLaw Y}
    {Q : L → Labels n L → FiniteLaw Y}

namespace RootView
variable (h : RootView i p K Q)
include h

theorem movement_rest :
    p.after K (sitesGap p) ≤ 2/n+p.after (restObs Q) (sitesGap p) := by
  have he y (hy : (p.output K).weight y ≠ 0) :
      sitesGap p (p.posterior K y) ≤ 2/n+sitesGap p (p.posterior (restObs Q) y) := by
    rw [← sub_le_iff_le_add,sitesGap,sitesGap,← expect_sub,expect_uniform,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.sum_eq_single i]
    · exact (sub_le_self _ (msgGap_nonneg _ _)).trans (msgGap_two _ _)
    · intro j _ hj; rw [h.rest_belief y hy hj,sub_self]
    · simp
  unfold after
  rw [← h.rest_output,← (p.output K).expect_const (2/n),← expect_add]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : (p.output K).weight y = 0
  · rw [hy,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he y hy) ((p.output K).nonneg _)

theorem movement_all [Nontrivial L] (S : Sym L) :
    p.after K (sitesGap p) ≤ 2/n+(uniform L).expect (fun a => p.after (Q a) (sitesGap p)) := by
  apply h.movement_rest.trans
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_left _ S.hr.1
  have hi := p.hide_le (uniform L) Q ((Direction.noisy S n).separation_support p)
  rw [funext (fun q => S.sep_sites p q),after_mul] at hi
  simp only [after_mul,expect_mul_left] at hi
  exact hi

end RootView
end Astra

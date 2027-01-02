module
public import Visibility.DegreeLimit
public import Visibility.Coarsest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real (exp exp_add exp_pos exp_injective)
open MeasureTheory
namespace SBM

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t : ℝ}

def ByDegree : Prop := ∀ a b, π.val a = π.val b ↔ M.degree a = M.degree b

private theorem iso_translate (f : L → ℝ) (b : L) (s r : ℝ) :
    M.isoLimit (fun a => f a * (exp (-(r*M.degree a)) - exp (-(r*M.degree b)))) s =
    M.isoLimit f (s+r) - M.isoLimit f s * exp (-(r*M.degree b)) := by
  simp only [isoLimit,← expect_mul_right,← expect_sub]
  apply expect_congr
  intro a
  rw [add_mul,neg_add,exp_add]
  ring

omit [Fintype C] in
private theorem separate_degree (hp : M.ByDegree π) (a : L) (S : Finset L)
    (f : L → ℝ) (hu : ∀ b, π.val b ≠ π.val a → b ∉ S → f b = 0)
    (ht : 0 < t) (h : ∀ s, 0 < s → s ≤ t → M.isoLimit f s = 0) :
    M.classMean π (π.val a) f = 0 := by
  classical
  induction S using Finset.induction_on generalizing f t with
  | empty =>
    have he : M.isoLimit f t = exp (-(t*M.degree a)) * M.classMean π (π.val a) f := by
      rw [isoLimit,expect,classMean,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : π.val b = π.val a
      · rw [(hp _ _).mp hb]
        simp only [part,hb,↓reduceIte]
        ring
      · simp [hu b hb (by simp),part,hb]
    exact (mul_eq_zero.mp (he.symm.trans (h t ht le_rfl))).resolve_left
      (exp_pos _).ne'
  | @insert b S _ ih =>
    by_cases hb : π.val b = π.val a
    · refine ih f ?_ ht h
      intro c hc hu'
      exact hu c hc (by simp [hu',show c ≠ b from fun e => hc (e ▸ hb)])
    let r := t/2
    have hr : 0 < r := half_pos ht
    let w := fun i => exp (-(r*M.degree i))
    let g := fun i => f i * (w i - w b)
    have hne : w a - w b ≠ 0 := by
      intro e
      have h0 := neg_injective (exp_injective (sub_eq_zero.mp e))
      exact hb ((hp b a).mpr (mul_left_cancel₀ hr.ne' h0).symm)
    have hg : M.classMean π (π.val a) g = 0 := by
      refine ih g ?_ hr ?_
      · intro c hc hu'
        by_cases he : c = b
        · simp [g,he]
        · simp [g,hu c hc (by simp [he,hu'])]
      · intro s hs hsr
        unfold g w
        rw [M.iso_translate, h (s+r) (add_pos hs hr) (by unfold r at *; linarith),
          h s hs (hsr.trans (half_le_self ht.le))]
        ring
    apply (mul_eq_zero.mp (show M.classMean π (π.val a) f * (w a - w b) = 0
      from ?_)).resolve_right hne
    rw [← hg,classMean,Finset.sum_mul,classMean]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : π.val i = π.val a
    · have h0 : w i = w a := by unfold w; rw [(hp i a).mp he]
      unfold g
      rw [h0,mul_assoc]
    · simp [part,he]

omit [Fintype C] in
/-- Sufficient for high-probability recovery at any positive density, in every
model including those with more structure inside some degree classes. -/
theorem degree_high (ht : 0 < t) (hp : M.ByDegree π) {f : L → ℝ}
    (hf : ∃ c, M.classMean π c f ≠ 0) : M.High t f := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨a,rfl⟩ := π.property c
  by_contra hn
  apply hc
  apply M.separate_degree π hp a Finset.univ f (by simp) ht
  intro s hs hst
  exact by_contradiction fun h => hn (M.high_mono hs.le ht hst (M.iso_high hs h))

def DegreesSeparate := ∀ a b, M.degree a = M.degree b → M.kernel a = M.kernel b

omit [Fintype C] [DecidableEq C] in
theorem degree_classes (hp : M.ByDegree π) (hd : M.DegreesSeparate)
    {μ : Law L} (hm : M.HasPrior μ) : M.Classes π μ := by
  intro a b
  rw [hp]
  refine ⟨fun he v _ => ?_,M.same_degree hm⟩
  unfold field
  rw [hd a b he]

theorem degree_quotient (ht : 0 < t) (hp : M.ByDegree π) (hd : M.DegreesSeparate) :
    M.Equitable π ∧ (M.quotient π).F t = M.F t ∧
      (M.quotient π).topH t = M.topH t := by
  obtain ⟨μ,hμ⟩ := M.top_exists ht.le
  have hc := M.degree_classes π hp hd hμ.1.1.1
  have he := M.classes_equitable π ht hμ.1.1 hc
  exact ⟨he,(M.value_top_test π ht he).mpr ⟨μ,hμ,fun a b => (hc a b).mp⟩⟩

end SBM
end Visibility

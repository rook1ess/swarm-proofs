module
public import Visibility.RegularRecovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L J C : Type*} [Fintype L] [Fintype J] (M : SBM L)
    (e : L ≃ J) {n : ℕ} {t s : ℝ} (ht : 0 < t)

/-- Rewrite tB on an arbitrary enumeration of the labels. -/
def effective (ht : 0 < t) : SBM J where
  prior := {
    weight := fun i => M.prior.weight (e.symm i)
    nonneg := fun _ => M.prior.nonneg _
    total := (Equiv.sum_comp e.symm _).trans M.prior.total }
  full := fun _ => M.full _
  kernel := fun i j => t*M.kernel (e.symm i) (e.symm j)
  positive := fun _ _ => mul_pos ht (M.positive _ _)
  symmetric := fun _ _ => congrArg (t * ·) (M.symmetric _ _)

theorem effective_prior (i : L) :
    (M.effective e ht).prior.weight (e i) = M.prior.weight i := by simp [effective]

theorem effective_kernel (i j : L) :
    (M.effective e ht).kernel (e i) (e j) = t * M.kernel i j := by simp [effective]

theorem effective_expect (s : ℝ) (F : Sample n J → ℝ) :
    ((M.effective e ht).joint n s).expect F =
      (M.joint n (s*t)).expect fun z => F (e ∘ z.1,z.2) := by
  rw [Model.joint,Model.joint,expect_bind,expect_bind]
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr e)
  intro x
  change _ = ((M.effective e ht).iid n).weight (e ∘ x) *
    ((M.effective e ht).channel s (e ∘ x)).expect (fun g => F (e ∘ x,g))
  have h : (M.effective e ht).rate s (e ∘ x) = M.rate (s*t) x := by
    funext i
    simp only [Model.rate,Function.comp_apply,effective_kernel,mul_assoc]
  simp only [Model.iid,FiniteLaw.pi,Function.comp_apply,effective_prior,Model.channel,h]

theorem effective_prob (s : ℝ) (A : Sample n J → Prop) :
    prob ((M.effective e ht).joint n s) A =
      prob (M.joint n (s*t)) (fun z => A (e ∘ z.1,z.2)) := by
  rw [prob,effective_expect]; rfl

theorem effective_graph (A : Graph n → Prop) :
    prob ((M.effective e ht).law n 1) A = prob (M.law n t) A := by
  rw [prob,prob,← marginal,← M.marginal,effective_expect,one_mul]

theorem effective_high (s : ℝ) (f : J → ℝ) :
    (M.effective e ht).High s f ↔ M.High (s*t) (f ∘ e) := by
  simp only [High,wins,effective_prob,correlation,signedSum,Function.comp_apply]

theorem strict_pair [DecidableEq L] (ht : 0 < t) (a b : L) :
    ¬(M.leftRel t).r a b ↔ ∃ s ∈ Set.Ioo 0 t, M.Separates s a b := by
  constructor
  · intro h
    obtain ⟨v,hv,hvt,hh⟩ := M.left_stable ht
    obtain ⟨u,hu,hu'⟩ := exists_between hvt
    have hp := hv.trans hu
    refine ⟨u,⟨hp,hu'⟩,M.pair_sufficient hp ?_⟩
    rwa [(hh u hu hu').1]
  · rintro ⟨u,hu,hs⟩ he
    exact M.no_current_pair hu.1 (M.now_left hu.1 hu.2 he) hs

theorem effective_pair [DecidableEq L] [DecidableEq J] (s : ℝ) (a b : L) :
    (M.effective e ht).Separates s (e a) (e b) ↔ M.Separates (s*t) a b := by
  have he : (M.effective e ht).contrast (e a) (e b) ∘ e = M.contrast a b := by
    funext i
    simp [contrast,tag,effective_prior]
  rw [separates_iff,separates_iff,effective_high,he]

theorem effective_left (a b : L) :
    ((M.effective e ht).leftRel 1).r (e a) (e b) ↔ (M.leftRel t).r a b := by
  classical
  rw [← not_iff_not,strict_pair _ zero_lt_one,M.strict_pair ht]
  constructor
  · rintro ⟨s,⟨hs,hs'⟩,h⟩
    exact ⟨s*t,⟨mul_pos hs ht,mul_lt_of_lt_one_left ht hs'⟩,(M.effective_pair e ht s a b).mp h⟩
  · rintro ⟨s,⟨hs,hs'⟩,h⟩
    exact ⟨s/t,⟨div_pos hs ht,(div_lt_one ht).mpr hs'⟩,(M.effective_pair e ht _ a b).mpr
      (by rwa [div_mul_cancel₀ _ ht.ne'])⟩

def regroup (π : Grouping L C) : Grouping J C :=
  ⟨π.val ∘ e.symm,π.property.comp e.symm.surjective⟩

theorem effective_classes (π : Grouping L C) (hπ : M.Classes π (M.leftLaw t).val) :
    (M.effective e ht).Classes (regroup e π) ((M.effective e ht).leftLaw 1).val := by
  intro i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  change _ ↔ ((M.effective e ht).leftRel 1).r (e a) (e b)
  rw [M.effective_left e ht]
  simp only [regroup,Function.comp_apply,Equiv.symm_apply_apply]
  exact hπ a b

end SBM
end Visibility

module
public import Visibility.Support

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
namespace SBM
variable (M : SBM L) (π : Grouping L C) {μ : Law L} {t : ℝ}

/-- The article's field criterion, evaluated on the whole topological support. -/
def Same (μ : Law L) (a b : L) :=
  ∀ v ∈ μ.toMeasure.support, M.field a v = M.field b v

def Classes (μ : Law L) : Prop :=
  ∀ a b, π.val a = π.val b ↔ M.Same μ a b

def classMean (c : C) (f : L → ℝ) := ∑ a, M.part π c a * f a

theorem same_iff (a b : L) :
    M.Same μ a b ↔ ∫ v, (M.field a v - M.field b v)^2 ∂μ.toMeasure = 0 := by
  rw [← kills_iff (f := fun v => M.field a v - M.field b v)
    ((M.field_cont a).sub (M.field_cont b))]
  simp only [Same,Kills,sub_eq_zero]

theorem same_degree (hm : M.HasPrior μ) {a b : L} (h : M.Same μ a b) :
    M.degree a = M.degree b := by
  rw [← M.field_mean hm,← M.field_mean hm]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with v hv
  exact h v hv

theorem null_prior (hm : M.HasPrior μ) {f : L → ℝ} (hf : NullDir μ f) :
    M.prior.expect f = 0 := by
  have he : M.prior.expect f = linearTest f M.centre :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,← M.linear_mean hm]
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with v hv
  exact hf _ hv

omit [Fintype C] in
private theorem isolate (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ) (a : L)
    (s : Finset L) (f : L → ℝ) (hf : NullDir μ f)
    (hs : ∀ b, π.val b ≠ π.val a → b ∉ s → f b = 0) :
    M.classMean π (π.val a) f = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [← M.null_prior hm.1 hf]
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : π.val b = π.val a
    · simp [part,he]
    · simp [hs b he (by simp)]
  | @insert b s _ ih =>
    by_cases he : π.val b = π.val a
    · apply ih f hf
      intro i hi h
      exact hs i hi (by simp [h,show i ≠ b from fun e => hi (e ▸ he)])
    have hne : ¬ M.Same μ a b := fun h => he ((hp _ _).mpr h).symm
    unfold Same at hne
    push Not at hne
    obtain ⟨v,hv,hv'⟩ := hne
    let g := fun i => f i * (M.field i v - M.field b v)
    have hg : M.classMean π (π.val a) g = 0 := by
      apply ih g (M.null_mul ht hm hf hv (M.field b v))
      intro i hi h
      by_cases e : i = b
      · simp [g,e]
      · simp [g,hs i hi (by simp [h,e])]
    apply (mul_eq_zero.mp (show M.classMean π (π.val a) f *
        (M.field a v - M.field b v) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hv')
    rw [← hg,classMean,Finset.sum_mul,classMean]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : π.val i = π.val a
    · unfold g
      rw [(hp i a).mp h v hv,mul_assoc]
    · simp [part,h]

omit [Fintype C] in
theorem null_class (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ)
    {f : L → ℝ} (hf : NullDir μ f) (c : C) : M.classMean π c f = 0 := by
  obtain ⟨a,rfl⟩ := π.property c
  exact M.isolate π ht hm hp a Finset.univ f hf (by simp)

theorem sum_classes (f : L → ℝ) (g : C → ℝ) :
    ∑ a, M.prior.weight a * f a * g (π.val a) = ∑ c, M.classMean π c f * g c := by
  simp only [classMean,Finset.sum_mul,part,ite_mul,zero_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset C))]
  simp

theorem class_null (ht : 0 < t) (hm : M.Fixed t μ)
    (hp : ∀ a b, π.val a = π.val b → M.Same μ a b)
    {f : L → ℝ} (hf : ∀ c, M.classMean π c f = 0) : NullDir μ f := by
  rw [M.zero_linear_iff ht hm]
  intro k v hv
  let z := fun a => Real.exp (-t * (M.degree a - 1)) * ∏ i, M.field a (v i)
  let g := fun c => z (Function.surjInv π.property c)
  have he (a) : g (π.val a) = z a := by
    have hh := hp _ a (Function.surjInv_eq π.property (π.val a))
    unfold g z
    rw [M.same_degree hm.1 hh]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => hh _ (hv i))
  calc
    _ = ∑ a, M.prior.weight a * f a * g (π.val a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [he,star]
      unfold z
      ring
    _ = 0 := by simp [M.sum_classes π f g,hf]

/-- Exact kernel of the second moment for every fixed law, not just an optimizer. -/
theorem moment_zero_iff (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ) (f : L → ℝ) :
    (∫ v, (linearTest f v)^2 ∂μ.toMeasure) = 0 ↔ ∀ c, M.classMean π c f = 0 := by
  rw [← kills_iff (linear_cont f)]
  exact ⟨fun h => M.null_class π ht hm hp h,
    M.class_null π ht hm (fun a b => (hp a b).mp)⟩

omit [Fintype C] in
theorem classes_equitable (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ) :
    M.Equitable π := by
  intro a b he c
  have hn : NullDir μ (fun i => M.kernel a i - M.kernel b i) := by
    intro v hv
    have h := (hp a b).mp he v hv
    simp only [linearTest,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have h := M.null_class π ht hm hp hn c
  simpa only [classMean,mul_sub,Finset.sum_sub_distrib,sub_eq_zero,row] using h

end SBM
end Visibility

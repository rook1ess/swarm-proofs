module
public import Visibility.WindowSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Pin
variable {L : Type*} [Fintype L]

/-- Compactness argument used for the two extreme laws. -/
theorem compact_penalty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set X} (hs : IsClosed S) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ S, 0 ≤ g x) (hz : ∀ x ∈ S, g x = 0 → f x ≤ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ ε + c * g x := by
  let T := S ∩ {x | ε ≤ f x}
  have ht : IsCompact T := (hs.inter (isClosed_le continuous_const hf)).isCompact
  by_cases he : T.Nonempty
  · obtain ⟨u,hu,hmin⟩ := ht.exists_isMinOn he hg.continuousOn
    obtain ⟨v,hv,hmax⟩ := ht.exists_isMaxOn he hf.continuousOn
    have hu' : 0 < g u := lt_of_le_of_ne (hn u hu.1) fun e =>
      hε.not_ge ((show ε ≤ f u from hu.2).trans (hz u hu.1 e.symm))
    have hc := div_pos (hε.trans_le (show ε ≤ f v from hv.2)) hu'
    refine ⟨_,hc,fun x hx => ?_⟩
    by_cases hx' : ε ≤ f x
    · have hx'' : x ∈ T := ⟨hx,hx'⟩
      have h := mul_le_mul_of_nonneg_left (show g u ≤ g x from hmin hx'') hc.le
      rw [div_mul_cancel₀ _ hu'.ne'] at h
      exact ((show f x ≤ f v from hmax hx'').trans h).trans (le_add_of_nonneg_left hε.le)
    · exact (not_le.mp hx').le.trans (le_add_of_nonneg_right (mul_nonneg hc.le (hn x hx)))
  · exact ⟨1,one_pos,fun x hx =>
      (le_of_not_ge fun hx' => he ⟨x,hx,hx'⟩).trans
        (le_add_of_nonneg_right (mul_nonneg zero_le_one (hn x hx)))⟩

namespace SBM
variable (M : SBM L) {t ε : ℝ}

/-- Candidate support for subsequential limits of empirical posteriors. -/
def between (t : ℝ) :=
  {x : M.Domain | M.Fixed t x.val ∧ M.leftLaw t ≤ x ∧ x ≤ M.rightLaw t}

theorem between_closed (ht : 0 < t) : IsClosed (M.between t) :=
  ((M.fixed_compact ht.le).isClosed.preimage continuous_subtype_val).inter
    ((isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const))

theorem pen_left (ht : 0 < t) (f : L → ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M.between t,
      energy f x.val - energy f (M.leftLaw t).val ≤ ε +
        c * (M.H x.val - M.H (M.leftLaw t).val) := by
  apply compact_penalty (M.between_closed ht)
    (((energy_cont f).comp continuous_subtype_val).sub continuous_const)
    ((M.H_cont.comp continuous_subtype_val).sub continuous_const) _ _ hε
  · exact fun x hx => sub_nonneg.mpr (M.H_mono hx.2.1)
  · intro x hx h
    have he := M.ordered_H_eq ht (M.left_max ht).1 hx.1 hx.2.1 (sub_eq_zero.mp h).symm
    simp only [Pi.sub_apply,Function.comp_apply,he,sub_self,le_refl]

theorem pen_right (ht : 0 < t) (f : L → ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M.between t,
      energy f (M.rightLaw t).val - energy f x.val ≤ ε +
        c * (M.H (M.rightLaw t).val - M.H x.val) := by
  apply compact_penalty (M.between_closed ht)
    (continuous_const.sub ((energy_cont f).comp continuous_subtype_val))
    (continuous_const.sub (M.H_cont.comp continuous_subtype_val)) _ _ hε
  · exact fun x hx => sub_nonneg.mpr (M.H_mono hx.2.2)
  · intro x hx h
    have he := M.ordered_H_eq ht hx.1 (M.right_max ht).1 hx.2.2 (sub_eq_zero.mp h).symm
    simp only [Pi.sub_apply,Function.comp_apply,he,sub_self,le_refl]

variable [DecidableEq L]

def sampleEval (t : ℝ) (m n : ℕ) (F : Law L → ℝ) : ℝ :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    (M.law n t).expect fun g => randomPins (uniform (Fin n)) (labelsAt n) m
      (fun Q => F (emp Q)) (M.post t g)
  else 0

theorem sample_H (t : ℝ) (m n : ℕ) : M.sampleEval t m n M.H = M.pinH t m n := rfl

theorem sample_energy (t : ℝ) (m n : ℕ) (f : L → ℝ) :
    M.sampleEval t m n (energy f) = M.pinned t f m n := by
  rw [sampleEval,pinned]
  split
  · simp only [emp,empirical_energy]
    rfl
  · rfl

theorem sample_const (t : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : ℝ) :
    M.sampleEval t m n (fun _ => a) = a := by
  rw [sampleEval,dite_eq_left hn]
  simp only [pins_const _ _ _ _ hm,expect_const]

theorem sample_sub (t : ℝ) (m n : ℕ) (F G : Law L → ℝ) :
    M.sampleEval t m n (fun Q => F Q - G Q) = M.sampleEval t m n F - M.sampleEval t m n G := by
  simp only [sampleEval]
  split <;> simp only [pins_sub,expect_sub,sub_zero]

theorem sample_scale (t : ℝ) (m n : ℕ) (c : ℝ) (F : Law L → ℝ) :
    M.sampleEval t m n (fun Q => c * F Q) = c * M.sampleEval t m n F := by
  simp only [sampleEval]
  split <;> simp only [pins_mul,expect_mul_left,mul_zero]

/-- A separate graph statement. In the iterated limit, only fixed laws in
the canonical interval contribute to bounded continuous tests. -/
def PosteriorSupport (t : ℝ) :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) →
  ∀ g : Law L → ℝ, Continuous g → ∀ B : ℝ, (∀ x ∈ M.between t, g x.val ≤ B) →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n g ≤ B+δ

end SBM
end Visibility

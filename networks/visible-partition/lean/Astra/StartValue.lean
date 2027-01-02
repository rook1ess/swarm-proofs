module

public import Astra.Price

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Supply

variable {L Y : Type*} [Fintype L] [Nontrivial L] [Fintype Y] {n : ℕ} [NeZero n]

namespace Sym
variable (S : Sym L) {M : ℝ} (D : Direction L Y) (f : C(Msg L,ℝ))

theorem charge_value (hM : 0 < M) (A : Balanced L) :
    S.localValue M A (S.charge D f n) = S.localValue M A f +
      unitRate n * (S.localValue M A (S.evalStep D.law f) - S.localValue M A f) := by
  have : IsProbabilityMeasure (S.BP M A.val) := S.bp_prob hM.le A.property
  have he : ⇑(S.charge D f n) = fun x => f x + unitRate n*(S.evalStep D.law f x - f x) :=
    funext fun x => S.charge_eq D f x
  have hi := compact_int (μ := S.BP M A.val) f.continuous
  have hj := compact_int (μ := S.BP M A.val) (S.evalStep D.law f).continuous
  simp only [localValue,he]
  have hk : Integrable (fun x => unitRate n*(S.evalStep D.law f x - f x)) (S.BP M A.val) :=
    (hj.sub hi).const_mul _
  rw [integral_add hi hk,integral_const_mul,integral_sub hj hi]
  ring

theorem charge_error {A B : Balanced L} (h : Extra M (unitRate n) A B ⟨D.law,D.law_centered⟩)
    (hf : S.RegularTest f) :
    |S.localValue M A (S.charge D f n) - S.localValue M B f| ≤
      unitRate n ^ 2 * S.markBound := by
  rw [S.charge_value D f h.pos,abs_sub_comm,← sub_sub]
  exact S.local_replace h hf

def start (M : ℝ) (A : Supply L) (h : Fits M 0 A) :=
  S.localValue M (input h blank.law) f

omit [NeZero n] in
theorem start_zero (M : ℝ) (A : Supply L) (h : Fits M 0 A) :
    S.start 0 M A h = S.ψ M (input h blank.law).val := by
  simp [start,localValue]

theorem start_blank (M : ℝ) (h : Fits M 0 (blank (L := L))) :
    S.start f M blank h = f (origin L) := by
  have hd := S.delete_idle h.time h.pos.le blank.law.property (input h blank.law).property
    (blank_dilution h blank.law)
  have hf := S.fixed_trivial h.time
  have hp : S.ψ 0 (trivialLaw L) = 0 := by simpa [Φ] using S.potential_trivial 0
  unfold start localValue
  rw [← hd.1,← hd.2]
  change S.ψ 0 (trivialLaw L) + ∫ x, f x ∂S.BP 0 (trivialLaw L) = _
  rw [hp,hf.2,zero_add]
  change (∫ x, f x ∂Measure.dirac (origin L)) = _
  rw [integral_dirac]

def InitialApprox (n : ℕ) (A : Supply L) :=
  ∀ (R Q : Supply L) (M : ℝ) (hR : Fits M 0 R) (hQ : Fits M 0 Q),
    Q.mass = R.mass + A.mass →
    (∀ g : Msg L → ℝ, Continuous g → Q.moment g = R.moment g + A.moment g) →
    |S.start f M R hR - S.ψ M (input hQ blank.law).val| ≤
      A.mass*unitRate n*S.markBound

theorem initial_empty (n : ℕ) : S.InitialApprox 0 n blank := by
  intro R Q M hR hQ he hm
  have e : input hQ blank.law = input hR blank.law := by
    apply Subtype.ext; apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    apply mul_left_cancel₀ hQ.pos.ne'
    rw [input_int hQ _ g.continuous,input_int hR _ g.continuous,hm _ g.continuous,he]
    simp [blank,moment]
  rw [start_zero,e,sub_self,abs_zero]
  simp [blank]

theorem initial_add {A : Supply L} (hf : S.RegularTest f) (ha : S.InitialApprox f n A) :
    S.InitialApprox (S.charge D f n) n (A.push (unitRate_pos n).le ⟨D.law,D.law_centered⟩) := by
  intro R Q M hR hQ he hm
  let u := (⟨D.law,D.law_centered⟩ : Balanced L)
  let P := R.push (unitRate_pos n).le u
  rw [push_mass] at he
  have hp : P.mass = R.mass + unitRate n := rfl
  have hP : Fits M 0 P := ⟨hQ.pos,le_rfl,by linarith [hQ.cap,A.nonneg]⟩
  have hk := ha P Q M hP hQ (by linarith) (by
    intro g hg
    have hu := hm _ hg
    unfold P u
    rw [push_int _ _ _ hg] at hu ⊢
    linarith)
  have hs : Extra M (unitRate n) (input hR blank.law) (input hP blank.law) u :=
    ⟨hQ.pos,(unitRate_pos n).le,(push_inc _ hR u hP).change blank.law⟩
  have hl := S.charge_error D f hs hf
  apply (abs_sub_le _ (S.start f M P hP) _).trans
  exact (add_le_add hl hk).trans_eq (by rw [push_mass]; ring)

end Sym
end Astra

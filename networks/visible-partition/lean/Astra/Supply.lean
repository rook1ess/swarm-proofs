module

public import Astra.Thinning

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

/-- A centered collection of observations with its total intensity. -/
structure Supply (L : Type*) [Fintype L] where
  mass : ℝ
  nonneg : 0 ≤ mass
  law : Balanced L

namespace Supply
variable {L : Type*} [Fintype L] [Nonempty L]
  (A B : Supply L) {M t : ℝ}

def blank : Supply L := ⟨0,le_rfl,⟨trivialLaw L,trivial_centered⟩⟩
def key (ht : 0 ≤ t) (x : Balanced L) : Supply L := ⟨t,ht,x⟩
def moment (f : Msg L → ℝ) := A.mass * ∫ u, f u ∂A.law.val.toMeasure

def joinLaw (h : 0 < A.mass+B.mass) : Law L :=
  ⟨ENNReal.ofReal (A.mass/(A.mass+B.mass)) • A.law.val.toMeasure +
    ENNReal.ofReal (B.mass/(A.mass+B.mass)) • B.law.val.toMeasure,by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add
      (div_nonneg A.nonneg h.le) (div_nonneg B.nonneg h.le),← add_div,div_self h.ne',
      ENNReal.ofReal_one]⟩

omit [Nonempty L] in
theorem joinLaw_int (h : 0 < A.mass+B.mass) {f : Msg L → ℝ} (hf : Continuous f) :
    (A.mass+B.mass) * (∫ u, f u ∂(A.joinLaw B h).toMeasure) = A.moment f + B.moment f := by
  change _ * (∫ u, f u ∂(ENNReal.ofReal (A.mass/(A.mass+B.mass)) • A.law.val.toMeasure +
    ENNReal.ofReal (B.mass/(A.mass+B.mass)) • B.law.val.toMeasure)) = _
  rw [integral_add_measure ((compact_int hf).smul_measure ENNReal.ofReal_ne_top)
    ((compact_int hf).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg A.nonneg h.le), ENNReal.toReal_ofReal (div_nonneg B.nonneg h.le),
    smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc,← mul_assoc (A.mass+B.mass),
    mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  rfl

omit [Nonempty L] in
theorem join_centered (h : 0 < A.mass+B.mass) : Centered (A.joinLaw B h) := by
  intro a
  apply mul_left_cancel₀ h.ne'
  rw [joinLaw_int _ _ h (coord_cont a),moment,moment,A.law.property,B.law.property,add_mul]

def join : Supply L :=
  ⟨A.mass+B.mass,add_nonneg A.nonneg B.nonneg,
    if h : 0 < A.mass+B.mass then ⟨A.joinLaw B h,A.join_centered B h⟩ else blank.law⟩

theorem join_mass : (A.join B).mass = A.mass+B.mass := rfl

theorem join_int {f : Msg L → ℝ} (hf : Continuous f) :
    (A.join B).moment f = A.moment f + B.moment f := by
  unfold moment join
  split
  · exact A.joinLaw_int B ‹_› hf
  · have ha : A.mass = 0 := by linarith [A.nonneg,B.nonneg]
    have hb : B.mass = 0 := by linarith [A.nonneg,B.nonneg]
    simp [ha,hb]

def push (ht : 0 ≤ t) (x : Balanced L) := A.join (key ht x)

theorem push_mass (ht : 0 ≤ t) (x : Balanced L) : (A.push ht x).mass = A.mass+t := rfl

theorem push_int (ht : 0 ≤ t) (x : Balanced L) {f : Msg L → ℝ} (hf : Continuous f) :
    (A.push ht x).moment f = A.moment f + t*(∫ u, f u ∂x.val.toMeasure) := A.join_int _ hf

structure Fits (M t : ℝ) (A : Supply L) : Prop where
  pos : 0 < M
  time : 0 ≤ t
  cap : t + A.mass ≤ M

variable {A B} (h : Fits M t A)

def combine (x : Balanced L) : Supply L :=
  (A.push h.time x).push (show 0 ≤ M-(A.mass+t) by linarith [h.cap]) blank.law

def input (x : Balanced L) := (combine h x).law

theorem combine_mass (x : Balanced L) : (combine h x).mass = M := by
  rw [combine,push_mass,push_mass]; ring

theorem input_int (x : Balanced L) {f : Msg L → ℝ} (hf : Continuous f) :
    M * (∫ u, f u ∂(input h x).val.toMeasure) =
      A.moment f + t*(∫ u, f u ∂x.val.toMeasure) + (M-(A.mass+t))*f (origin L) := by
  have he : (∫ u, f u ∂(blank (L := L)).law.val.toMeasure) = f (origin L) := by
    change (∫ u, f u ∂Measure.dirac (origin L)) = _
    rw [integral_dirac]
  have hm : M * (∫ u, f u ∂(input h x).val.toMeasure) = (combine h x).moment f := by
    rw [moment,combine_mass]; rfl
  rw [hm,combine,push_int _ _ _ hf,push_int _ _ _ hf,he]

theorem input_mono {x y : Balanced L} (hxy : Refines x.val y.val) :
    Refines (input h x).val (input h y).val := by
  intro f hf
  apply le_of_mul_le_mul_left _ h.pos
  rw [input_int h x hf.1,input_int h y hf.1]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (hxy f hf) h.time) _) _

theorem input_cont : Continuous (input h) := by
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  have he (x : Balanced L) := (eq_div_iff h.pos.ne').mpr
    ((mul_comm _ _).trans (input_int h x f.continuous))
  change Continuous (fun x => ∫ u, f u ∂(input h x).val.toMeasure)
  simp only [he]
  exact ((continuous_const.add (continuous_const.mul
    ((law_cont f.continuous).comp continuous_subtype_val))).add continuous_const).div_const _

end Supply
end Astra

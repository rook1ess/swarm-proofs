module
public import Visibility.OrderedEquality
public import Visibility.TangentEnvelope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Astra.Binary

theorem kl_rigid {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (he : Real.log r * x + (1-r)*y = remainder Λ Real.log x y) :
    x = r*y := by
  have hh : r*y*Λ (x/(r*y)) = remainder Λ Real.log x y - (Real.log r*x + (1-r)*y) := by
    simp only [remainder,Λ,Real.log_div hx.ne' (mul_pos hr hy).ne',Real.log_mul hr.ne' hy.ne']
    field_simp
    ring
  rw [he,sub_self] at hh
  exact (div_eq_one_iff_eq (mul_pos hr hy).ne').mp
    (Λ_eq (div_pos hx (mul_pos hr hy)) ((mul_eq_zero.mp hh).resolve_left (mul_pos hr hy).ne'))

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L}

def SquareZero (μ ν : Law L) :=
  M.coupling ν ν - M.coupling ν μ = M.coupling μ ν - M.coupling μ μ

theorem tangent_cont (μ : Law L) (a : L) : Continuous (fun z => M.tangent μ z a) := by
  have hc : Continuous (Function.uncurry fun z v =>
      Real.log (M.link z v) * (M.field a v - M.link z v)) :=
    (M.link_cont.log (fun _ => (M.link_pos _ _).ne')).mul
      (((M.field_cont a).comp continuous_snd).sub M.link_cont)
  have h := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

def diffFlat (h : Astra.Refines μ ν) (he : M.SquareZero μ ν) : FlatTest μ ν where
  f u := M.probe ν u - M.probe μ u
  T z y := (linearTest (M.tangent ν z) y - linearTest (M.tangent μ z) y) +
    (M.probe ν z - M.probe μ z)
  cont := by
    have hc (p : Law L) : Continuous (fun w : Msg L × Msg L => linearTest (M.tangent p w.1) w.2) :=
      continuous_finsetSum _ fun a _ =>
        ((M.tangent_cont p a).comp continuous_fst).mul ((coord_cont a).comp continuous_snd)
    exact ((hc ν).sub (hc μ)).add (((M.probe_cont ν).sub (M.probe_cont μ)).comp continuous_fst)
  lin z := by
    refine ⟨fun a => 1 * (M.tangent ν z a - M.tangent μ z a) + (M.probe ν z - M.probe μ z),?_⟩
    funext y
    rw [linear_combo,linear_diff,one_mul]
  touch z := by rw [M.tangent_zero,M.tangent_zero,sub_zero,zero_add]
  bound z y := by
    have hh := h _ (M.rem_supported z y)
    rw [M.rem_eval,M.rem_eval] at hh
    linarith
  eq := by
    rw [integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ)),
      integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ))]
    exact he.symm

def remFlat (a b : Msg L) (he : ∫ u, M.rem a b u ∂μ.toMeasure =
    ∫ u, M.rem a b u ∂ν.toMeasure) : FlatTest μ ν where
  f := M.rem a b
  T z y := Real.log (M.link b z / M.link a z) * M.link b y +
    (1 - M.link b z / M.link a z) * M.link a y
  cont := by
    have hr := (M.link_cont_right b).div (M.link_cont_right a) fun _ => (M.link_pos _ _).ne'
    have hl := hr.log fun _ => (div_pos (M.link_pos _ _) (M.link_pos _ _)).ne'
    exact ((hl.comp continuous_fst).mul ((M.link_cont_right b).comp continuous_snd)).add
      (((continuous_const.sub hr).comp continuous_fst).mul ((M.link_cont_right a).comp continuous_snd))
  lin z := by
    let r := M.link b z / M.link a z
    refine ⟨fun i => Real.log r * M.field i b + (1-r)*M.field i a,?_⟩
    funext y
    rw [linear_two,M.link_linear,M.link_linear,M.link_comm y b,M.link_comm y a]
  touch z := kl_touch (M.link_pos _ _) (M.link_pos _ _)
  bound z y := kl_support (M.link_pos _ _) (M.link_pos _ _)
    (div_pos (M.link_pos _ _) (M.link_pos _ _))
  eq := he

/-- Applying the same contact twice turns the zero mixed Jensen difference
into a two-by-two determinant identity. -/
theorem determinant_at (h : Astra.Refines μ ν) (he : M.SquareZero μ ν)
    {z y : Msg L} (H : Joined μ ν z y) :
    M.link y y * M.link z z = (M.link y z)^2 := by
  have hg : ∫ u, M.rem z y u ∂μ.toMeasure = ∫ u, M.rem z y u ∂ν.toMeasure := by
    rw [M.rem_eval,M.rem_eval]
    have ht := H (M.diffFlat h he)
    simp only [diffFlat] at ht
    linarith
  have hd := kl_rigid (M.link_pos y y) (M.link_pos z y)
    (div_pos (M.link_pos y z) (M.link_pos z z)) (H (M.remFlat z y hg))
  rw [M.link_comm z y] at hd
  rw [hd,sq]
  have := M.link_pos z z
  field_simp
theorem determinant (h : Astra.Refines μ ν) (he : M.SquareZero μ ν)
    {y : Msg L} (hy : y ∈ ν.toMeasure.support) :
    ∃ z ∈ μ.toMeasure.support, M.link y y * M.link z z = (M.link y z)^2 := by
  obtain ⟨z,hz,H⟩ := common_contact h hy
  exact ⟨z,hz,M.determinant_at h he H⟩

end SBM
end Visibility

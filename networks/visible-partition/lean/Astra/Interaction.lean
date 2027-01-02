module

public import Astra.Compact
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter Topology

theorem Λ_eq {x : ℝ} (hx : 0 < x) (h : Λ x = 0) : x = 1 := by
  have hh : (Real.sqrt x - 1)^2 = 0 := le_antisymm ((Λ_sqrt hx).trans_eq h) (sq_nonneg _)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  simpa only [he,one_pow] using (Real.sq_sqrt hx.le).symm

theorem zero_on_support {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (h : ∫ x, f x ∂μ = 0)
    {x : X} (hx : x ∈ μ.support) : f x = 0 := by
  have ha : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hn) (compact_int hf)).mp h
  by_contra he
  have hu : {u | f u ≠ 0} ∈ 𝓝 x :=
    (isClosed_eq hf continuous_const).isOpen_compl.mem_nhds he
  exact (Measure.mem_support_iff_forall x |>.mp hx _ hu).ne' (ae_iff.mp ha)

namespace Sym
variable {L : Type*} [Fintype L] (S : Sym L)

def probe (μ : Law L) (u : Msg L) := ∫ v, Λ (S.link u v) ∂μ.toMeasure

theorem probe_cont (μ : Law L) : Continuous (S.probe μ) := by
  have h : Continuous (Function.uncurry (fun u v => Λ (S.link u v))) :=
    ((S.link_cont.mul (S.link_cont.log fun z => (S.link_pos _ _).ne')).sub S.link_cont).add
      continuous_const
  have hh := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) h isCompact_univ
  simp only [Measure.restrict_univ] at hh
  exact hh

theorem probe_nonneg (μ : Law L) (u : Msg L) : 0 ≤ S.probe μ u :=
  integral_nonneg fun v => Λ_nonneg (S.link_pos u v)

theorem link_cont_right (u : Msg L) : Continuous (S.link u) :=
  S.link_cont.comp (continuous_const.prodMk continuous_id)

theorem link_mean [Nonempty L] {μ : Law L} (hm : Centered μ) (u : Msg L) :
    ∫ v, S.link u v ∂μ.toMeasure = 1 := by
  simp only [link_rows]
  rw [integral_finsetSum _ (f := fun a v => u.val a * S.row a v)
    (fun a _ => (compact_int (S.row_cont a)).const_mul _)]
  simp only [integral_const_mul, S.row_mean hm,mul_one,u.property.2]

theorem link_comm (u v : Msg L) : S.link u v = S.link v u := by
  simp only [link,mul_comm]

theorem coupling_comm (μ ν : Law L) : S.coupling μ ν = S.coupling ν μ := by
  have hc : Continuous (fun z : Msg L × Msg L => Λ (S.link z.1 z.2)) :=
    ((S.link_cont.mul (S.link_cont.log fun z => (S.link_pos _ _).ne')).sub S.link_cont).add
      continuous_const
  unfold coupling
  rw [← integral_prod _ (compact_int hc), integral_prod_symm _ (compact_int hc)]
  simp only
  exact integral_congr_ae <| Eventually.of_forall fun v =>
    integral_congr_ae <| Eventually.of_forall fun u => congrArg Λ (S.link_comm _ _)

variable [Nonempty L]

theorem link_self_eq (u : Msg L) (he : S.link u u = 1) : u = origin L := by
  unfold link at he
  have he' : qreal L * (∑ i, u.val i * u.val i) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show S.r * (qreal L * (∑ i, u.val i * u.val i)-1) = 0
      by linarith)).resolve_left S.hr.1.ne')
  have h0 : ∑ i, (qreal L*u.val i - 1)^2 = 0 := by
    have hterm (i : L) : (qreal L*u.val i - 1)^2 =
        qreal L^2 * (u.val i*u.val i) - (2*qreal L)*u.val i + 1 := by ring
    simp only [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      u.property.2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ + qreal L * 1 = _
    linarith [congrArg (fun x => qreal L*x) he']
  apply Subtype.ext
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0 i (Finset.mem_univ _)
  have hu := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact mul_left_cancel₀ (qpos L).ne' (hu.trans (mul_inv_cancel₀ (qpos L).ne').symm)

theorem coupling_pos {μ : Law L} (h : μ ≠ trivialLaw L) : 0 < S.coupling μ μ := by
  apply lt_of_le_of_ne (S.coupling_nonneg _ _)
  intro hz
  have hu : ∀ᵐ u ∂μ.toMeasure, u = origin L := by
    have hs : ∀ᵐ u ∂μ.toMeasure, u ∈ μ.toMeasure.support := Measure.support_mem_ae
    filter_upwards [hs] with u hsu
    have h₁ := zero_on_support (S.probe_cont μ) (S.probe_nonneg μ) hz.symm hsu
    have hc := S.link_cont_right u
    have hl : Continuous (fun v => Λ (S.link u v)) :=
      ((hc.mul (hc.log fun v => (S.link_pos u v).ne')).sub hc).add continuous_const
    have h₂ := zero_on_support hl (fun v => Λ_nonneg (S.link_pos u v)) h₁ hsu
    exact S.link_self_eq u (Λ_eq (S.link_pos u u) h₂)
  apply h
  apply eq_trivial_of_sep
  intro a b
  unfold separation
  have hh : (fun u : Msg L => |u.val a-u.val b|) =ᵐ[μ.toMeasure] (fun _ => 0) := by
    filter_upwards [hu] with u he
    simp [he,origin]
  rw [integral_congr_ae hh,integral_zero]

end Sym
end Astra

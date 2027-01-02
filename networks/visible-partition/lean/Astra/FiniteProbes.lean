module

public import Astra.BalancedTest

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw

theorem finite_rows {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {g : X → Y → ℝ} (hg : Continuous (Function.uncurry g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset X, ∀ u : X, ∃ v ∈ T, ∀ w : Y, |g u w - g v w| < ε := by
  let E (v : X) := {z : X × Y | ε ≤ |g z.1 z.2 - g v z.2|}
  let O (v : X) := (Prod.fst '' E v)ᶜ
  have ho (v : X) : IsOpen (O v) := by
    have hc : Continuous (fun z : X × Y => (v,z.2)) := continuous_const.prodMk continuous_snd
    have hE : IsClosed (E v) := isClosed_le continuous_const (hg.sub (hg.comp hc)).abs
    exact (hE.isCompact.image continuous_fst).isClosed.isOpen_compl
  have hs (u : X) : u ∈ O u := by
    rintro ⟨⟨v,w⟩,hv,rfl⟩
    simp only [E,Set.mem_ofPred_eq,sub_self,abs_zero] at hv
    exact hε.not_ge hv
  have hc : Set.univ ⊆ ⋃ v, O v := fun u _ => Set.mem_iUnion.mpr ⟨u,hs u⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover O ho hc
  refine ⟨T,?_⟩
  intro u
  obtain ⟨v,hv,hu⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ u))
  exact ⟨v,hv,fun w => lt_of_not_ge (fun h => hu ⟨(u,w),h,rfl⟩)⟩

namespace Sym
variable {L : Type*} [Fintype L] (S : Sym L) {ε : ℝ}

def ProbeNet (ε : ℝ) (T : Finset (Msg L)) :=
  ∀ u : Msg L, ∃ v ∈ T, ∀ μ : Law L, |S.probe μ u - S.probe μ v| ≤ ε

theorem finite_probes (hε : 0 < ε) : ∃ T, S.ProbeNet ε T := by
  have h : Continuous (Function.uncurry (fun u v => Λ (S.link u v))) :=
    ((S.link_cont.mul (S.link_cont.log fun z => (S.link_pos _ _).ne')).sub S.link_cont).add
      continuous_const
  obtain ⟨T,hT⟩ := finite_rows h hε
  refine ⟨T,?_⟩
  intro u
  obtain ⟨v,hv,he⟩ := hT u
  refine ⟨v,hv,?_⟩
  intro μ
  have hi (w : Msg L) : Integrable (fun x => Λ (S.link w x)) μ.toMeasure :=
    compact_int (((S.link_cont_right w).mul ((S.link_cont_right w).log
      fun x => (S.link_pos _ _).ne')).sub (S.link_cont_right w) |>.add continuous_const)
  rw [probe,probe,← integral_sub (hi u) (hi v)]
  refine (abs_integral_le_integral_abs (μ := μ.toMeasure) (f := fun x => Λ (S.link u x) - Λ (S.link v x))).trans ?_
  refine (integral_mono ((hi u).sub (hi v)).abs (integrable_const ε)
    (fun x => (he x).le)).trans_eq ?_
  simp

variable [Nontrivial L] {c : ℝ} (hc : Tiny L c)
  {T : Finset (Msg L)} (hT : S.ProbeNet ε T)

def testSum (T : Finset (Msg L)) (μ ν : Law L) :=
  ∑ v ∈ T, |S.coupling μ (hc.point v).law - S.coupling ν (hc.point v).law|

include hT in
theorem uniform_probe (μ ν : Law L) (u : Msg L) :
    c * |S.probe μ u - S.probe ν u| ≤
      S.testSum hc T μ ν + (2*c*S.upper)^2 + 2*c*ε := by
  obtain ⟨v,hv,he⟩ := hT u
  have h : |S.probe μ u - S.probe ν u| ≤ |S.probe μ v - S.probe ν v| + 2*ε := by
    have hi := he ν
    rw [abs_sub_comm] at hi
    linarith [he μ,abs_sub_le (S.probe μ u) (S.probe μ v) (S.probe ν u),
      abs_sub_le (S.probe μ v) (S.probe ν v) (S.probe ν u)]
  have hs : |S.coupling μ (hc.point v).law - S.coupling ν (hc.point v).law| ≤
      S.testSum hc T μ ν := Finset.single_le_sum (f := fun w =>
        |S.coupling μ (hc.point w).law - S.coupling ν (hc.point w).law|)
        (fun _ _ => abs_nonneg _) hv
  linarith [mul_le_mul_of_nonneg_left h hc.pos.le,S.point_error hc μ ν v]

include hT in
theorem uniform_coupling (μ ν ρ : Law L) :
    c * |S.coupling μ ρ - S.coupling ν ρ| ≤
      S.testSum hc T μ ν + (2*c*S.upper)^2 + 2*c*ε := by
  rw [S.coupling_comm μ ρ,S.coupling_comm ν ρ]
  have h := (compact_int (μ := ρ.toMeasure) (S.probe_cont μ)).sub
    (compact_int (S.probe_cont ν))
  change c * |(∫ x, S.probe μ x ∂ρ.toMeasure) - ∫ x, S.probe ν x ∂ρ.toMeasure| ≤ _
  rw [← integral_sub (compact_int (S.probe_cont μ)) (compact_int (S.probe_cont ν))]
  apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc.pos.le).trans
  rw [← integral_const_mul]
  exact (integral_mono (h.abs.const_mul c) (integrable_const _)
    (S.uniform_probe hc hT μ ν)).trans_eq (by simp)

end Sym
end Astra

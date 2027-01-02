module
public import Visibility.Twins
public import Visibility.Splits

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t : ℝ}

/-- Every equitable grouping respects degree classes. -/
theorem respects_degree (h : M.Equitable π) {a b} (he : π.val a = π.val b) :
    M.degree a = M.degree b := by
  rw [← M.quotient_degree π h a,← M.quotient_degree π h b,he]

theorem twins_value (h : M.Twins π) (ht : 0 < t) :
    (M.quotient π).F t = M.F t ∧ (M.quotient π).topH t = M.topH t := by
  obtain ⟨μ,hμ⟩ := M.top_exists ht.le
  refine (M.value_top_test π ht (M.twins_equitable π h)).mpr ⟨μ,hμ,?_⟩
  intro a b hab v _
  unfold field
  rw [h a b hab]

theorem degree_exists : ∃ m : ℕ, ∃ ρ : Grouping L (Fin m), M.ByDegree ρ := by
  let r := Setoid.ker M.degree
  let q := Quotient.mk r
  have hq : Function.Surjective q := Quotient.mk_surjective
  have : Finite (Quotient r) := Finite.of_surjective q hq
  let _ := Fintype.ofFinite (Quotient r)
  let e := Fintype.equivFin (Quotient r)
  exact ⟨_,⟨e ∘ q,e.surjective.comp hq⟩,fun _ _ => e.injective.eq_iff.trans Quotient.eq⟩

omit [Fintype C] [DecidableEq C] in
theorem by_degree_twins (hd : M.DegreesSeparate) (hp : M.ByDegree π) : M.Twins π :=
  fun a b he => hd _ _ ((hp a b).mp he)

theorem degree_coarsest (hd : M.DegreesSeparate) (ht : 0 < t) :
    Coarsest (M.byValue t) (Setoid.ker M.degree) ∧
      Coarsest (M.byBoth t) (Setoid.ker M.degree) := by
  obtain ⟨m,ρ,hp⟩ := M.degree_exists
  obtain ⟨he,hv,hh⟩ := M.degree_quotient ρ ht hp hd
  exact ⟨⟨⟨m,ρ,⟨he,hv⟩,hp⟩,fun _ π h _ _ => M.respects_degree π h.1⟩,
    ⟨⟨m,ρ,⟨he,hv,hh⟩,hp⟩,fun _ π h _ _ => M.respects_degree π h.1⟩⟩

def Signal (f : L → ℝ) := ∃ c, M.classMean π c f ≠ 0

/-- A graph-to-BP classification for the family where two equal-degree
labels are necessarily kernel twins. B may be singular or indefinite and
the prior is arbitrary. Both criteria follow for every real direction. -/
theorem degree_recovery (hd : M.DegreesSeparate) (hp : M.ByDegree π)
    (ht : 0 < t) (f : L → ℝ) :
    (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal π f) ∧
    (¬ M.Signal π f → M.Invisible t f) ∧
    (∀ μ, M.Fixed t μ →
      (M.Signal π f ↔ 0 < ∫ u, (linearTest f u)^2 ∂μ.toMeasure)) := by
  have h0 (hn : ¬ M.Signal π f) : M.Invisible t f := by
    unfold Signal at hn
    push Not at hn
    exact M.twins_invisible π (M.by_degree_twins π hd hp) hn t
  have h1 := fun h => M.degree_high π ht hp (f := f) h
  have h2 : M.Mean t f → M.Signal π f := fun hm => by
    by_contra hn
    exact Invisible.not_mean M t f (h0 hn) hm
  refine ⟨⟨fun h => h2 (High.mean _ _ _ h),h1⟩,
    ⟨h2,fun h => High.mean _ _ _ (h1 h)⟩,h0,?_⟩
  intro μ hm
  have he := M.moment_zero_iff π ht hm (M.degree_classes π hp hd hm.1) f
  have hn : 0 ≤ ∫ u, (linearTest f u)^2 ∂μ.toMeasure :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  rw [lt_iff_le_and_ne, and_iff_right hn,ne_comm,ne_eq,he]
  simp only [Signal,not_forall,Ne]

theorem degree_result (hd : M.DegreesSeparate) (ht : 0 < t) :
    (∃! r, Coarsest (M.byValue t) r) ∧
    (∃! r, Coarsest (M.byBoth t) r) ∧
    ∃ m : ℕ, ∃ ρ : Grouping L (Fin m), M.ByDegree ρ ∧
      (∀ s n, M.law n s = (M.quotient ρ).law n s) ∧
      (∀ f, (M.High t f ↔ M.Signal ρ f) ∧ (M.Mean t f ↔ M.Signal ρ f) ∧
        (¬ M.Signal ρ f → M.Invisible t f)) := by
  obtain ⟨h₁,h₂⟩ := M.degree_coarsest hd ht
  obtain ⟨m,ρ,hp⟩ := M.degree_exists
  refine ⟨⟨_,h₁,fun _ h => coarsest_unique h h₁⟩,⟨_,h₂,fun _ h => coarsest_unique h h₂⟩,
    m,ρ,hp,M.twins_law ρ (M.by_degree_twins ρ hd hp),?_⟩
  intro f
  obtain ⟨hh,hm,hi,_⟩ := M.degree_recovery ρ hd hp ht f
  exact ⟨hh,hm,hi⟩

/-- At density zero the joint law is unchanged by replacing the kernel by a
constant kernel. A centered direction then has vanishing expected correlation. -/
theorem zero_invisible {f : L → ℝ} (hf : M.prior.expect f = 0) :
    M.Invisible 0 f := by
  let D : SBM L := ⟨⟨M.prior,fun _ _ => 1,fun _ _ => zero_lt_one,fun _ _ => rfl⟩,M.full⟩
  have : Nonempty L := M.inhabited
  let ρ : Grouping L Unit := ⟨fun _ => (), fun _ => ⟨Classical.arbitrary L,rfl⟩⟩
  have h : D.Invisible 0 f := D.twins_invisible ρ (fun _ _ _ => rfl)
    (fun c => by cases c; simpa [classMean,part,ρ,D,expect] using hf) 0
  have he (n : ℕ) : M.joint n 0 = D.joint n 0 := by
    rw [Model.joint, Model.joint]
    congr 1
    funext y
    simp [Model.channel,Model.rate]
  intro x
  simpa only [gain,he] using h x

end SBM
end Visibility

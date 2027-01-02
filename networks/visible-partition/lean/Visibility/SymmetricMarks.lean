module
public import Visibility.UpperTail

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L : Type*} [Fintype L] {M : SBM L} {k j : ℕ}

def prepend (y : Msg L) (v : Children L k) : Children L (k+1) :=
  Fin.cons (α := fun _ => Msg L) y v

theorem prepend_cont :
    Continuous (fun p : Msg L × Children L k => prepend p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [prepend,Fin.cons_zero]; exact continuous_fst
  · simp only [prepend,Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

theorem prepend_prod (M : SBM L) (a : L) (y : Msg L) (v : Children L k) :
    ∏ i, M.field a (prepend y v i) = M.field a y * ∏ i, M.field a (v i) := by
  simp [prepend,Fin.prod_univ_succ]

theorem append_prod (M : SBM L) (a : L) (v : Children L k) (w : Children L j) :
    ∏ i, M.field a (Fin.append v w i) = (∏ i, M.field a (v i)) * ∏ i, M.field a (w i) := by
  simp [Fin.prod_univ_add]

/-- A continuous statistic of the vector of likelihood products. -/
structure MarkTest (M : SBM L) where
  F : ∀ k, Children L k → ℝ
  cont : ∀ k, Continuous (F k)
  dep : ∀ {k j} (v : Children L k) (w : Children L j),
    (∀ a, ∏ i, M.field a (v i) = ∏ i, M.field a (w i)) → F k v = F j w

namespace MarkTest

def site (M : SBM L) (t : ℝ) (f : C(Msg L,ℝ)) : MarkTest M where
  F _ := M.test t f
  cont _ := M.test_cont _ f.continuous
  dep := by
    intro k j v w he
    have hs (a : L) : M.star t a v = M.star t a w := by rw [SBM.star,SBM.star,he]
    have hm : M.mass t v = M.mass t w := Finset.sum_congr rfl fun a _ => hs a
    have hr : M.root t v = M.root t w := by
      apply Subtype.ext
      funext a
      change M.star t a v / M.mass t v = M.star t a w / M.mass t w
      rw [hs,hm]
    rw [SBM.test,SBM.test,hm,hr]

variable (F : MarkTest M) (μ ν : Law L)

def push : MarkTest M where
  F k v := ∫ y, F.F (k+1) (prepend y v) ∂μ.toMeasure
  cont k := by
    have hc : Continuous (Function.uncurry fun (v : Children L k) y =>
        F.F (k+1) (prepend y v)) := (F.cont _).comp (prepend_cont.comp continuous_swap)
    have h := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hc isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h
  dep v w he := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => F.dep _ _ fun a => ?_
    rw [prepend_prod,prepend_prod,he]

def one (k : ℕ) := ∫ v, F.F k v ∂draws μ k

def two (k j : ℕ) :=
  ∫ v, ∫ w, F.F (k+j) (Fin.append v w) ∂draws ν j ∂draws μ k

theorem one_next (k : ℕ) : F.one μ (k+1) = (F.push μ).one μ k := draws_cons μ k (F.cont _)

theorem two_cont (k j : ℕ) :
    Continuous (fun v : Children L k => ∫ w, F.F (k+j) (Fin.append v w) ∂draws ν j) := by
  have hc : Continuous (Function.uncurry fun (v : Children L k) w =>
      F.F (k+j) (Fin.append v w)) := (F.cont _).comp append_cont
  have h := continuous_parametric_integral_of_continuous (μ := draws ν j) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem two_left (k j : ℕ) : F.two μ ν (k+1) j = (F.push μ).two μ ν k j := by
  rw [two,draws_cons μ k (F.two_cont ν _ _)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hc : Continuous (Function.uncurry fun (y : Msg L) (w : Children L j) =>
      F.F (k+1+j) (Fin.append (prepend y v) w)) :=
    (F.cont _).comp (append_cont.comp
      ((prepend_cont.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
  change (∫ y, ∫ w, F.F (k+1+j) (Fin.append (prepend y v) w) ∂draws ν j ∂μ.toMeasure) = _
  rw [integral_integral_swap (compact_int hc)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => F.dep _ _ fun a => ?_)
  rw [append_prod,prepend_prod,prepend_prod,append_prod,mul_assoc]

theorem two_right (k j : ℕ) : F.two μ ν k (j+1) = (F.push ν).two μ ν k j := by
  unfold two
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hc : Continuous (fun w : Children L (j+1) => F.F (k+(j+1)) (Fin.append v w)) :=
    (F.cont _).comp (append_cont.comp (continuous_const.prodMk continuous_id))
  dsimp only
  rw [draws_cons ν j hc]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => F.dep _ _ fun a => ?_)
  change (∏ i, M.field a (Fin.append v (prepend y w) i)) =
    ∏ i, M.field a (prepend y (Fin.append v w) i)
  rw [append_prod,prepend_prod,prepend_prod,append_prod,mul_left_comm]

theorem zero : F.one μ 0 = F.two μ ν 0 0 := by
  let z : Children L 0 := fun i => Fin.elim0 i
  have h {k} (v : Children L k) (hk : k = 0) : F.F k v = F.F 0 z := by
    subst k
    exact F.dep _ _ fun _ => by simp
  simp only [one,two,h _ rfl,integral_const,probReal_univ,one_smul]

end MarkTest
end Visibility

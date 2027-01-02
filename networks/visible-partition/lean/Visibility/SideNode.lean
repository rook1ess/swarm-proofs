module
public import Visibility.SideCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real

theorem avg_cont {X Y : Type*} [TopologicalSpace X] [Fintype Y]
    (p : FiniteLaw Y) {f : X → Y → ℝ} (h : ∀ y, Continuous (fun x => f x y)) :
    Continuous (fun x => p.expect (f x)) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (h y)

theorem avg_integral {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Fintype Y]
    (p : FiniteLaw Y) {f : X → Y → ℝ} (h : ∀ y, Continuous (fun x => f x y)) :
    ∫ x, p.expect (f x) ∂μ = p.expect (fun y => ∫ x, f x y ∂μ) := by
  unfold expect
  rw [integral_finsetSum _ (fun y _ => (compact_int (μ := μ) (h y)).const_mul _)]
  simp only [integral_const_mul]

namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
    {k : ℕ} {t : ℝ}

def node (t : ℝ) (v : Children L k) := W.base.expect (fun y => Λ (W.factor M t v y))

def drift (t : ℝ) (v : Children L k) :=
  W.base.expect fun y => W.factor M t v y * log (W.factor M t v y) *
    (linearTest M.degree (W.message M t v y)-1)

def baseNode (t : ℝ) (v : Children L k) := W.node M t v + W.drift M t v

theorem node_cost (t : ℝ) (v : Children L k) :
    W.node M t v = Λ (M.mass t v) + M.test t W.cost v :=
  W.cost_join (M.root t v) (M.mass_pos t v)

theorem node_cont (t : ℝ) : Continuous (W.node M (k := k) t) := by
  rw [funext (W.node_cost (k := k) M t)]
  exact (M.lambda_mass_cont t).add (M.test_cont t W.cost_cont)

theorem drift_joint :
    Continuous (fun z : ℝ × Children L k => W.drift M z.1 z.2) := by
  apply avg_cont W.base
  intro y
  exact ((W.factor_joint M y).mul ((W.factor_joint M y).log
    fun z => (W.factor_pos M z.1 z.2 y).ne')).mul
      (((linear_cont _).comp (W.message_joint M y)).sub continuous_const)

theorem drift_cont (t : ℝ) : Continuous (W.drift M (k := k) t) :=
  by simpa only [Function.comp_def,id_eq] using (W.drift_joint (k := k) M).comp
       (show Continuous (fun v : Children L k => (t,v)) from continuous_const.prodMk continuous_id)

theorem base_cont (t : ℝ) : Continuous (W.baseNode M (k := k) t) :=
  (W.node_cont M t).add (W.drift_cont M t)

theorem factor_increment {μ : Law L} (hm : M.HasPrior μ) (i : Fin (k+1)) (v : Children L k) (y : Y) :
    (∫ u, Λ (W.factor M t (insertChild i u v) y) ∂μ.toMeasure) =
      Λ (W.factor M t v y) +
      W.factor M t v y * log (W.factor M t v y) * (linearTest M.degree (W.message M t v y)-1) +
      W.factor M t v y * M.probe μ (W.message M t v y) := by
  simp only [W.factor_insert,Λ_mul (W.factor_pos _ _ _ _) (M.link_pos _ _)]
  let x := W.factor M t v y
  let z := W.message M t v y
  have h₀ : Integrable (fun u => Λ (M.link z u)) μ.toMeasure := compact_int (M.log_link_cont _)
  have h₁ : Integrable (fun u => M.link z u - 1) μ.toMeasure :=
    (compact_int (M.link_cont_right _)).sub (integrable_const _)
  have h₂ : Integrable (fun u => Λ x + x * Λ (M.link z u)) μ.toMeasure :=
    (integrable_const _).add (h₀.const_mul _)
  rw [integral_add h₂ (h₁.const_mul _),integral_add (integrable_const _) (h₀.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (compact_int (M.link_cont_right _))
      (integrable_const _),M.link_mean hm]
  simp only [x,z,integral_const,probReal_univ,one_smul,SBM.probe]
  ring

theorem transfer (f : Msg L → ℝ) (t : ℝ) (v : Children L k) :
    W.base.expect (fun y => W.factor M t v y * f (W.message M t v y)) =
      M.test t (W.test f) v := by
  rw [SBM.test,test,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have := W.full y
  unfold factor ratio message
  field_simp

theorem node_increment {μ : Law L} (hm : M.HasPrior μ) (i : Fin (k+1)) (v : Children L k) :
    (∫ u, W.node M t (insertChild i u v) ∂μ.toMeasure) =
      W.baseNode M t v + M.test t (W.test (M.probe μ)) v := by
  have hc (y) : Continuous (fun u => Λ (W.factor M t (insertChild i u v) y)) := by
    simp only [W.factor_insert,Λ]
    have h : Continuous (fun u => W.factor M t v y * M.link (W.message M t v y) u) :=
      continuous_const.mul (M.link_cont_right _)
    exact ((h.mul (h.log fun u => (mul_pos (W.factor_pos _ _ _ _) (M.link_pos _ _)).ne')).sub
      h).add continuous_const
  unfold node
  rw [avg_integral W.base hc]
  simp only [W.factor_increment M hm,expect_add,W.transfer,baseNode,node,drift]

end Side
end Visibility

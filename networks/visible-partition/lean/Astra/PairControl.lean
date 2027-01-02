module

public import Astra.EnergySeries
public import Astra.PredictionControl

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory

variable {L : Type} [Fintype L]

def CommonInput (K : Law L → Law L) :=
  ∀ (μ ν : Law L) f, Continuous f → |gapEval (K μ) (K ν) f| ≤ |gapEval μ ν f|

namespace Sym
variable [Nontrivial L] (S : Sym L) (t : ℝ) (K : Law L → Law L)

def readError (μ : Law L) : Evaluator L := fun f => evalLaw μ f-S.readValue t (K μ) f
def readSize (μ : Law L) := sizeAt S.residualRate (S.readError t K μ)

theorem error_limited (ht : 0 ≤ t) (μ : Law L) : Limited (S.readError t K μ) :=
  (limited_law μ).diff (S.read_limited ht (K μ))

theorem readSize_nonneg (ht : 0 ≤ t) (μ : Law L) : 0 ≤ S.readSize t K μ :=
  (S.error_limited t K ht μ).size_nonneg S.residual_gt.le

theorem two_errors (ht : 0 ≤ t) (μ ν : Law L) :
    sizeAt S.residualRate (S.remainderEval (gapEval μ ν) t (K μ) (K ν)) ≤
    S.readSize t K μ + S.readSize t K ν := by
  have he : S.remainderEval (gapEval μ ν) t (K μ) (K ν) =
      fun f => S.readError t K μ f-S.readError t K ν f := by
    ext f
    exact sub_sub_sub_comm _ _ _ _
  rw [he]
  exact size_sub (S.error_limited t K ht μ) (S.error_limited t K ht ν) S.residual_gt.le

def pairRemainder (μ ν : Law L) :=
  S.coupling μ μ-S.coupling μ ν-(S.coupling ν μ-S.coupling ν ν)

theorem pair_energy (μ ν : Law L) :
    |S.pairRemainder μ ν| ≤ S.energyCost*(sizeAt S.testBase (gapEval μ ν))^2 := by
  have hh := S.mixed_bound μ ν μ ν
  have he (ξ : Law L) :
      (∫ u, gapEval μ ν (fun v => Λ (S.link u v)) ∂ξ.toMeasure) =
        S.coupling ξ μ-S.coupling ξ ν :=
    integral_sub (compact_int (S.probe_cont μ)) (compact_int (S.probe_cont ν))
  rw [gapEval,he,he,← sq] at hh
  exact hh

variable [DecidableEq L]

theorem pair_control {T : ℝ} (hT : 0 ≤ T) :
    ∃ (F : Finset (Direction L Bool)) (B : ℝ), 0 < B ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, ∀ K, CommonInput K → ∀ μ ν,
      |S.pairRemainder μ ν| ≤ S.energyCost *
        (S.readSize t K μ + S.readSize t K ν + B*S.testsTotal (gapEval μ ν) F)^2 := by
  obtain ⟨F,B,hB,h⟩ := S.read_compression hT
  refine ⟨F,B,hB,fun t ht K hK μ ν => ?_⟩
  have hh := (h _ (limited_gap μ ν) t ht _ _ (hK μ ν)).trans
    (add_le_add (S.two_errors t K ht.1 μ ν) le_rfl)
  exact (S.pair_energy μ ν).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((limited_gap μ ν).size_nonneg S.base_gt.le) hh 2) S.energyCost_pos.le)

end Sym
end Astra

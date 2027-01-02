module
public import Visibility.SideNode

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory Real
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {k : ℕ} {t : ℝ} {μ ν : Law L}

def update (ht : 0 ≤ t) (hm : M.HasPrior μ) := W.fuse (M.updateLaw ht hm)

def site (t : ℝ) (μ : Law L) (k : ℕ) := ∫ v, W.node M t v ∂draws μ k

def psi (t : ℝ) (μ : Law L) := poissonAverage (W.site M t μ) t

def potential (t : ℝ) (μ : Law L) := W.psi M t μ - t * M.H μ

theorem site_decomp (t : ℝ) (μ : Law L) (k : ℕ) :
    W.site M t μ k = M.site t μ k + ∫ v, M.test t W.cost v ∂draws μ k := by
  unfold site SBM.site
  simp only [W.node_cost]
  exact integral_add (compact_int (M.lambda_mass_cont t)) (compact_int
    (M.test_cont t W.cost_cont))

theorem site_sum (ht : 0 ≤ t) (μ : Law L) :
    HasSum (fun k => pois t k * W.site M t μ k) (W.psi M t μ) := by
  rw [psi,pois_expect]
  apply Summable.hasSum
  have h := (M.site_sum ht μ).summable.add (M.bpValue_sum ht μ ⟨W.cost,W.cost_cont⟩).summable
  simp only [W.site_decomp,mul_add]
  exact h

theorem psi_decomp (ht : 0 ≤ t) (μ : Law L) :
    W.psi M t μ = M.psi t μ + M.bpValue t μ ⟨W.cost,W.cost_cont⟩ := by
  apply (W.site_sum M ht μ).unique
  simp only [W.site_decomp,mul_add]
  exact (M.site_sum ht μ).add (M.bpValue_sum ht μ ⟨W.cost,W.cost_cont⟩)

theorem potential_cont (ht : 0 ≤ t) : Continuous (W.potential M t) := by
  unfold potential
  simp only [W.psi_decomp M ht]
  exact ((M.psi_continuous ht).add (M.bpValue_fixed ht _)).sub (continuous_const.mul M.H_cont)

theorem update_prior (ht : 0 ≤ t) (hm : M.HasPrior μ) : M.HasPrior (W.update M ht hm) :=
  W.fuse_prior (M.bp_prior ht hm)

theorem update_mono (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (ho : Astra.Refines μ ν) :
    Astra.Refines (W.update M ht hm) (W.update M ht hn) :=
  W.fuse_mono (M.bp_mono ht hm hn ho)

def mixedSite (t : ℝ) (m : Fin k → Law L) := ∫ z, W.node M t z ∂independent m
def mixedBase (t : ℝ) (m : Fin k → Law L) := ∫ z, W.baseNode M t z ∂independent m
def testedMean (t : ℝ) (m : Fin k → Law L) (ν : Law L) :=
  ∫ z, M.test t (W.test (M.probe ν)) z ∂independent m
def marginalSite (t : ℝ) (μ ν : Law L) (k : ℕ) := W.testedMean M t (fun _ : Fin k => μ) ν

theorem mixed_insert (t : ℝ) (m : Fin (k+1) → Law L) (i : Fin (k+1)) (h : M.HasPrior (m i)) :
    W.mixedSite M t m = W.mixedBase M t (m ∘ i.succAbove) +
      W.testedMean M t (m ∘ i.succAbove) (m i) := by
  unfold mixedSite mixedBase testedMean
  rw [separate_child m i (W.node_cont M t)]
  simp only [W.node_increment M h]
  exact integral_add (compact_int (W.base_cont M t))
    (compact_int (M.test_cont t (W.test_cont (M.probe_cont (m i)))))

theorem marginal_sum (ht : 0 ≤ t) (hm : M.HasPrior μ) (ν : Law L) :
    HasSum (fun k => pois t k * W.marginalSite M t μ ν k)
      (M.coupling (W.update M ht hm) ν) := by
  rw [SBM.coupling,update,W.fuse_eval _ (M.probe_cont ν)]
  exact (M.series ht hm (W.test_cont (M.probe_cont ν))).sum

theorem site_zero (t : ℝ) (μ ν : Law L) : W.site M t μ 0 = W.site M t ν 0 := by
  have he : draws μ 0 = draws ν 0 := by
    unfold draws
    congr 1
    funext i
    exact Fin.elim0 i
  rw [site,site,he]

end Side
end Visibility

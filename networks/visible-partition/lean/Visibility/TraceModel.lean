module
public import Visibility.WalkTrace
public import Visibility.EmbeddedLaw
public import Visibility.LoopCovariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Cycles
variable {n k : ℕ} {L : Type*} [Fintype L] (M : SBM L) (w : ℕ → ℝ)

def tiltMass (i : L) := M.prior.weight i * rowMean M w i

def transition : Matrix L L ℝ := Matrix.of (fun i j => tiltMass M w i * M.kernel i j)
def productPath (k : ℕ) (z : Pos k → L) :=
  ∏ j, rowMean M w (z j) * M.kernel (z j) (z (j+1))

variable [DecidableEq L]
def idealCount (k : ℕ) := ((transition M w)^(k+3)).trace

theorem trace_mean (k : ℕ) :
    (FiniteLaw.pi fun _ : Pos k => M.prior).expect (productPath M w k) =
      idealCount M w k := by
  rw [idealCount,trace_walk _ (k+2)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [FiniteLaw.pi,productPath,← Finset.prod_mul_distrib,transition,Matrix.of_apply,
    tiltMass,mul_assoc]

omit [DecidableEq L] in
theorem ideal_path (x : Loop k n) (z : Labels n L) :
    ideal M w (edges x) (verts x) z = productPath M w k (z ∘ x) / (n:ℝ)^(k+3) := by
  rw [ideal,rate_prod,verts,Finset.prod_image x.injective.injOn,productPath]
  simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,Function.comp_apply,one_mul,Pos]
  ring

theorem nominal_loop (x : Loop k n) :
    nominal M w (edges x) (verts x) = idealCount M w k / (n:ℝ)^(k+3) := by
  have : Nonempty L := M.inhabited
  rw [nominal,funext (ideal_path M w x),expect_div,Model.iid,
    restrict_iid M.prior x (productPath M w k),trace_mean]

theorem nominal_sum (k n : ℕ) :
    ∑ x : Loop k n, nominal M w (edges x) (verts x) = fraction n (k+3)*idealCount M w k := by
  simp only [nominal_loop,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Loop,Pos,
    Fintype.card_embedding_eq,Fintype.card_fin,fraction]
  ring

end Weighted
end Visibility

module
public import Visibility.ProfileMass
public import Visibility.SpinFeature
public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Real Quadrature
variable {n : ℕ} {D a : ℝ} {w : Fin n → ℝ}

def rankRate (w : Fin n → ℝ) (e : Edge n) := w e.val.1 * w e.val.2 / n
def signalRate (w : Fin n → ℝ) (a : ℝ) (x : Fin n → Spin) (e : Edge n) :=
  w e.val.1 * w e.val.2 * signal a (x e.val.1) (x e.val.2) / n
def marked (w : Fin n → ℝ) (x : Fin n → Spin) (i : Fin n) := w i * sign (x i)
def diagTerm (w : Fin n → ℝ) := (∑ i, w i ^ 2)/(2*n)

theorem rank_sum (w : Fin n → ℝ) : ∑ e, rankRate w e = massRate w - diagTerm w := by
  have he := edge_sum (fun i j => w i*w j) (fun _ _ => mul_comm _ _)
  simp only [← Finset.mul_sum,← Finset.sum_mul,← sq] at he
  rw [massRate,diagTerm,he]
  simp only [rankRate,← Finset.sum_div]
  ring

theorem signal_sum (w : Fin n → ℝ) (a : ℝ) (x : Fin n → Spin) :
    ∑ e, signalRate w a x e =
      massRate w - diagTerm w - a*(massRate (marked w x) - diagTerm (marked w x)) := by
  rw [← rank_sum,← rank_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold signalRate rankRate marked signal
  ring

theorem diag_nonneg (w : Fin n → ℝ) : 0 ≤ diagTerm w := by
  unfold diagTerm
  positivity

theorem diag_upper (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) (hn : 0 < (n:ℝ)) :
    diagTerm w ≤ D^2/2 := by
  rw [diagTerm,div_le_iff₀ (by positivity)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (hw i).1 (hw i).2 2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h]

theorem rank_prod (w : Fin n → ℝ) (g : Graph n) :
    ∏ e ∈ used g, rankRate w e = (∏ i, w i^degrees g i)/(n:ℝ)^count g := by
  rw [← degree_prod,count]
  simp only [rankRate,edgesProd,Finset.prod_div_distrib,Finset.prod_const]

theorem signal_prod (w : Fin n → ℝ) (a : ℝ) (x : Fin n → Spin) (g : Graph n) :
    ∏ e ∈ used g, signalRate w a x e =
      (∏ i, w i^degrees g i)/(n:ℝ)^count g *
      edgesProd g (fun i j => signal a (x i) (x j)) := by
  rw [← rank_prod,edgesProd,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  unfold signalRate rankRate
  ring

end Listing
end Visibility

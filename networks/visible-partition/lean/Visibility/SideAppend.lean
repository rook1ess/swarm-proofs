module
public import Visibility.SideTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace Side
variable {L Y Z : Type*} [Fintype L] [Fintype Y] [Fintype Z] (W : Side L Y) (V : Side L Z)

/-- Two independent channels on the same latent label. -/
def append : Side L (Y × Z) where
  kernel a := (W.kernel a).bind (fun _ => V.kernel a)
  base := W.base.bind (fun _ => V.base)
  positive _ _ := mul_pos (W.positive _ _) (V.positive _ _)
  full _ := mul_pos (W.full _) (V.full _)

theorem append_weight (u : Msg L) (p : Y × Z) :
    (W.append V).weight p u = W.weight p.1 u * V.weight p.2 (W.posterior p.1 u) := by
  conv_rhs => rhs; unfold weight linearTest
  rw [weight,linearTest,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm (W.weight p.1 u),W.bayes]
  change (W.kernel a).weight p.1 * (V.kernel a).weight p.2 * u.val a = _
  ring

theorem append_post (u : Msg L) (p : Y × Z) :
    (W.append V).posterior p u = V.posterior p.2 (W.posterior p.1 u) := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ ((W.append V).weight_pos p u).ne'
  rw [bayes,append_weight,mul_assoc,V.bayes,mul_left_comm (W.weight p.1 u),W.bayes]
  change (W.kernel a).weight p.1 * (V.kernel a).weight p.2 * u.val a = _
  ring

theorem append_test (f : Msg L → ℝ) (u : Msg L) :
    (W.append V).test f u = W.test (V.test f) u := by
  simp only [test,Fintype.sum_prod_type,append_post,append_weight,Finset.mul_sum,mul_assoc]

theorem append_fuse (μ : Law L) : (W.append V).fuse μ = V.fuse (W.fuse μ) := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [fuse_eval _ _ f.continuous,V.fuse_eval _ f.continuous,
    W.fuse_eval _ (V.test_cont f.continuous)]
  simp only [append_test]

theorem append_cost (u : Msg L) : (W.append V).cost u = W.cost u + W.test V.cost u :=
  chain_equiv (Equiv.refl (Y × Z)) _ _ (W.prob u) W.base
    (fun y => V.prob (W.posterior y u)) V.base
    (W.append_weight V u) (fun _ => rfl) (fun _ => W.weight_pos _ _) W.full
    (fun _ _ => V.weight_pos _ _) V.full

variable (M : SBM L) {t : ℝ} {x : M.Domain}

theorem psi_formula (ht : 0 ≤ t) (x : M.Domain) : W.psi M t x.val =
    M.psi t x.val + ∫ u, W.cost u ∂(M.updateLaw ht x.property).toMeasure := by
  rw [W.psi_decomp M ht,M.bpValue_eq ht x.property]
  rfl

theorem append_potential (ht : 0 ≤ t) (x : M.Domain) :
    (W.append V).potential M t x.val =
      W.potential M t x.val + ∫ u, V.cost u ∂(W.operator M ht x).val.toMeasure := by
  have he : (W.operator M ht x).val = W.fuse (M.updateLaw ht x.property) := rfl
  rw [potential,potential,psi_formula _ M ht,psi_formula W M ht,he,W.fuse_eval _ V.cost_cont]
  simp only [W.append_cost]
  rw [integral_add (compact_int W.cost_cont) (compact_int (W.test_cont V.cost_cont))]
  ring

theorem steady_append (ht : 0 ≤ t) (hx : W.Steady M ht x) :
    ∃ y : M.Domain, (W.append V).Steady M ht y ∧
      W.potential M t x.val + (∫ u, V.cost u ∂x.val.toMeasure) ≤
        (W.append V).potential M t y.val := by
  have he : ((W.append V).operator M ht x).val = V.fuse (W.operator M ht x).val :=
    W.append_fuse V _
  have hx' : W.operator M ht x = x := hx
  have ho : Astra.Refines x.val ((W.append V).operator M ht x).val := by
    rw [he,hx']
    exact V.fuse_ge _
  obtain ⟨y,hy,h⟩ := (W.append V).orbit_fixed M ht x (Or.inl ho)
  rw [W.append_potential V M ht,hx'] at h
  exact ⟨y,hy,h⟩

end Side
end Visibility

module
public import Visibility.RemoveLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Reindex
open Equiv
variable {n : ℕ}

def order (i j : Fin n) (h : i ≠ j) : Edge n :=
  if h' : i < j then ⟨(i,j),h'⟩ else ⟨(j,i),lt_of_le_of_ne (not_lt.mp h') h.symm⟩

def edge (e : Perm (Fin n)) (p : Edge n) : Edge n :=
  order (e p.val.1) (e p.val.2) (e.injective.ne p.property.ne)

theorem edge_inverse (e : Perm (Fin n)) (p : Edge n) : edge e.symm (edge e p) = p := by
  rcases p with ⟨⟨i,j⟩,h⟩
  change i < j at h
  by_cases he : e i < e j
  · simp [edge,order,he,h]
  · simp [edge,order,he,not_lt_of_ge h.le]

def edges (e : Perm (Fin n)) : Perm (Edge n) where
  toFun := edge e
  invFun := edge e.symm
  left_inv := edge_inverse e
  right_inv := edge_inverse e.symm

def labels (L : Type*) (e : Perm (Fin n)) : Perm (Labels n L) :=
  e.arrowCongr (Equiv.refl L)

def graph (e : Perm (Fin n)) : Perm (Graph n) :=
  (edges e).arrowCongr (Equiv.refl Bool)

theorem labels_apply {L : Type*} (e : Perm (Fin n)) (x : Labels n L) (i : Fin n) :
    labels L e x (e i) = x i := by
  change x (e.symm (e i)) = _
  rw [e.symm_apply_apply]

theorem graph_apply (e : Perm (Fin n)) (g : Graph n) (p : Edge n) :
    graph e g (edge e p) = g p := by
  change g (edge e.symm (edge e p)) = _
  rw [edge_inverse]

end Reindex

namespace SBM
open Reindex
variable {n : ℕ} {L : Type*} [Fintype L] (M : SBM L)

theorem iid_perm (e : Equiv.Perm (Fin n)) (x : Labels n L) :
    (M.iid n).weight (labels L e x) = (M.iid n).weight x := by
  change (∏ i, M.prior.weight (labels L e x i)) = ∏ i, M.prior.weight (x i)
  rw [← Equiv.prod_comp e (fun i => M.prior.weight (labels L e x i))]
  simp only [labels_apply]

theorem rate_perm (e : Equiv.Perm (Fin n)) (t : ℝ) (x : Labels n L) (p : Edge n) :
    M.rate t (labels L e x) (edge e p) = M.rate t x p := by
  unfold Model.rate edge Reindex.order
  split
  · simp only [labels_apply]
  · simp only [labels_apply,M.symmetric (x p.val.2) (x p.val.1)]

theorem channel_perm (e : Equiv.Perm (Fin n)) (t : ℝ) (x : Labels n L) (g : Graph n) :
    (M.channel t (labels L e x)).weight (graph e g) = (M.channel t x).weight g := by
  change (∏ p, (coin (M.rate t (labels L e x) p)).weight (graph e g p)) =
    ∏ p, (coin (M.rate t x p)).weight (g p)
  symm
  apply Fintype.prod_equiv (edges e)
  intro p
  change _ = (coin (M.rate t (labels L e x) (edge e p))).weight (graph e g (edge e p))
  rw [rate_perm,graph_apply]

end SBM
end Visibility

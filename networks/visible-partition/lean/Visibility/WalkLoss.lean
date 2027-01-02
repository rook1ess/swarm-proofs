module
public import Visibility.WalkKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable (h : Exchange M S Z μ ν)


def cost (w : Children L k) (u v a : Msg L) :=
  intensityKL (value M w u v) (value M w u a)

def loss (w : Children L k) (r v a : Msg L) :=
  (∑ i, r.val i * cost M w (vertex i) v a) - cost M w r v a

theorem cost_cont {X : Type*} [TopologicalSpace X] {p : X → Children L k} {f g a : X → Msg L}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) :
    Continuous (fun x => cost M (p x) (f x) (g x) (a x)) := by
  have h₁ := value_cont M hp hf hg
  have h₂ := value_cont M hp hf ha
  exact ((h₁.mul ((h₁.log fun x => (value_pos M (p x) (f x) (g x)).ne').sub
    (h₂.log fun x => (value_pos M (p x) (f x) (a x)).ne'))).sub h₁).add h₂

theorem loss_cont {X : Type*} [TopologicalSpace X] {p : X → Children L k} {f g a : X → Msg L}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) :
    Continuous (fun x => loss M (p x) (f x) (g x) (a x)) :=
  (continuous_finsetSum _ fun i _ => ((coord_cont i).comp hf).mul
    (cost_cont M hp continuous_const hg ha)).sub (cost_cont M hp hf hg ha)

theorem average_loss (μ : Law L) (k : ℕ) (r v a : Msg L) :
    (∫ w, loss M w r v a ∂draws μ k) =
    (∑ i, r.val i * (∫ w, cost M w (vertex i) v a ∂draws μ k)) -
      ∫ w, cost M w r v a ∂draws μ k := by
  have hc (u : Msg L) : Continuous (fun w : Children L k => cost M w u v a) :=
    cost_cont M continuous_id continuous_const continuous_const continuous_const
  have hi (i : L) : Continuous (fun w : Children L k => r.val i * cost M w (vertex i) v a) :=
    continuous_const.mul (hc _)
  have ht : Continuous (fun w : Children L k => ∑ i, r.val i * cost M w (vertex i) v a) :=
    continuous_finsetSum _ fun i _ => hi i
  unfold loss
  rw [integral_sub (compact_int ht) (compact_int (hc _)),
    integral_finsetSum _ (fun i _ => compact_int (hi i))]
  simp only [integral_const_mul]

include h in
theorem same_loss (k : ℕ) {r a : Msg L} (hr : r ∈ Z) (hv : v ∈ S) (ha : a ∈ S)
    (hj : ∀ i, vertex i ∈ Z) :
    (∫ w, loss M w r v a ∂draws μ k) = ∫ w, loss M w r v a ∂draws ν k := by
  rw [average_loss,average_loss]
  simp only [cost,same_KL M h k hr hv ha,same_KL M h k (hj _) hv ha]

end Walk
end Visibility

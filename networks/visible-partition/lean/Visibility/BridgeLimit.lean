module
public import Visibility.BridgeBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}


theorem Bridge.limit {I : Type*} {l : Filter I} [l.NeBot] {A : I → M.Domain → M.Domain}
    {a : I → ℝ} (hr : ∀ i, Bridge M (a i) b (A i)) (ht : Tendsto a l (𝓝 t))
    (hk : ∀ x, Tendsto (fun i => (A i x).val) l (𝓝 (K x).val)) :
    Bridge M t b K := by
  intro x y f hf e he
  have h₁ := ht.mul ((Star.eval_cont (extra M y.val f)).continuousAt.tendsto.comp (hk x))
  have h₂ := ((Star.eval_cont f).continuousAt.tendsto.comp (hk (onLine M x y (1/2)))).const_mul e⁻¹
  have h₃ := ((((ht.mul_const 16).mul_const b).rexp).mul_const ‖f‖).const_mul e
  exact le_of_tendsto_of_tendsto h₁ (h₂.add h₃) (Eventually.of_forall fun i => hr i x y f hf e he)

open MarkFlow
variable {Z : Type*} [Fintype Z] (H : Side L Z)

theorem clock_bridge (ht : 0 ≤ t) (hz : 0 ≤ z) (hb : ∀ i j, M.kernel i j ≤ b) :
    Bridge M t b (clock M W H ht z) :=
  Bridge.limit M (fun p => finite_bridge M (augmented W H 1 z p) ht hb)
    tendsto_const_nhds (fun x => clock_bp_limit M W H ht x.property 1 hz)

theorem no_cost {v c : ℝ} (h : ∀ a : ℝ, 0 < a → v ≤ a*c) : v ≤ 0 := by
  have hz : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := hz.mul_const c
  rw [zero_mul] at he
  exact ge_of_tendsto he (mem_of_superset self_mem_nhdsWithin fun a ha => h a ha)

theorem Bridge.zero (hB : Bridge M t b K) (ht : 0 < t) {f : C(Msg L,ℝ)}
    (hf : ∀ w, 0 ≤ f w) (he : Star.eval f (K (onLine M x y (1/2))).val = 0) :
    Star.eval (extra M y.val f) (K x).val = 0 := by
  have h : t*Star.eval (extra M y.val f) (K x).val ≤ 0 := by
    apply no_cost (c := exp (t*16*b)*‖f‖)
    intro a ha
    have hv := hB x y f hf a ha
    rwa [he,mul_zero,zero_add] at hv
  exact le_antisymm (nonpos_of_mul_nonpos_right h ht) (integral_nonneg (extra_nonneg M _ hf))

end Leaf
end Visibility

module
public import Visibility.WalkComparison

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b t ρ : ℝ} {r a : Msg L} {χ ζ : Law L}

open Ordered


/-- Only the loss after multiplying by an arbitrary strictly exponential
discount enters the closure argument. The two right inputs are integrated and
fixed respectively, with the fixed input also used for the mixing law. -/
def Stable (t : ℝ) (ζ : Law L) :=
  ∀ μ : Law L, ∀ r : Msg L, Interior r → ∀ c : ℝ, 0 < c → c < 1 →
    Tendsto (fun k : ℕ => (c*t)^k * risk M ζ μ r r k) atTop (𝓝 0)

theorem probe_vanish (h : Comparison M t d b μ ν χ ζ S)
    (hr : r ∈ S) (hi : Interior r) (hs : Stable M t ζ) (u : Msg L) :
    probeGap M μ ν u = 0 := by
  obtain ⟨i,_⟩ := SBM.some_pos r
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r.val
    ⟨i,Finset.mem_univ i⟩
  have hd := h.lower
  have hb := (h.box j j).1.trans (h.box j j).2
  have hb' := hd.trans hb
  have hp := sub_pos.mpr ((div_lt_one hb').mpr hb)
  have hq := sub_lt_self (1:ℝ) (div_pos hd hb')
  have hl := ((hs ν r hi _ hp hq).add (hs μ r hi _ hp hq)).const_mul
    (cubicConstant d b (r.val j))
  rw [add_zero,mul_zero] at hl
  apply abs_nonpos_iff.mp
  exact ge_of_tendsto hl (Eventually.of_forall fun k =>
    probe_bound M h hr (hi j) (fun i => hj i (Finset.mem_univ i)) k u)

end Walk
end Visibility

module
public import Visibility.GapComparison

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}


def Form (a : Msg L → ℝ) : Prop := ∃ c, ∀ u, a u = linearTest c u

variable {a b : Msg L → ℝ}

theorem Form.cont (h : Form a) : Continuous a := by
  obtain ⟨c,hc⟩ := h
  rw [funext hc]
  exact linear_cont _

theorem Form.combo (ha : Form a) (hb : Form b) (x y : ℝ) :
    Form (fun u => x*a u + y*b u) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  exact ⟨fun i => x*c i+y*d i,fun u => by simp only [linear_two,hc,hd]⟩

theorem Form.subtract (ha : Form a) (hb : Form b) (x : ℝ) :
    Form (fun u => a u-x*b u) := by
  simpa only [one_mul,neg_mul,← sub_eq_add_neg] using ha.combo hb 1 (-x)

theorem Form.multiply (ha : Form a) (x : ℝ) :
    Form (fun u => x*a u) := by
  simpa only [zero_mul,add_zero] using ha.combo ha x 0

theorem Form.total {I : Type*} [Fintype I] {A : I → Msg L → ℝ}
    (h : ∀ i, Form (A i)) : Form (fun u => ∑ i, A i u) := by
  choose c hc using h
  refine ⟨fun a => ∑ i, c i a,fun u => ?_⟩
  simp only [hc,linearTest,Finset.sum_mul]
  exact Finset.sum_comm

theorem Form.field (M : SBM L) (i : L) : Form (M.field i) :=
  ⟨M.kernel i,fun _ => rfl⟩

theorem Form.link (M : SBM L) (v : Msg L) : Form (M.link v) :=
  ⟨fun a => M.field a v,fun u => (M.link_comm _ _).trans (M.link_linear u v).symm⟩

def quadratic (ha : Form a) (hb : Form b) (hp : ∀ u, 0 < b u) : C(Msg L,ℝ) :=
  ⟨fun u => (a u)^2/b u,(ha.cont.pow 2).div hb.cont (fun u => (hp u).ne')⟩

def squareRem (a b : Msg L → ℝ) (z u : Msg L) :=
  (a u-a z/b z*b u)^2/b u

theorem square_rem_pos (a : Msg L → ℝ) (hp : ∀ u, 0 < b u) (z u : Msg L) :
    0 ≤ squareRem a b z u :=
  div_nonneg (sq_nonneg _) (hp u).le

theorem square_expansion (ha : Form a) (hb : Form b) (hp : ∀ u, 0 < b u) :
    Expansion (quadratic ha hb hp) (squareRem a b) := by
  constructor
  · intro z
    rw [squareRem,div_mul_cancel₀ _ (hp z).ne',sub_self]
    simp
  · intro z
    let c := a z/b z
    obtain ⟨v,hv⟩ := ha.combo hb (2*c) (-(c^2))
    refine ⟨v,fun u => ?_⟩
    rw [← hv]
    change (a u)^2/b u = _ + (a u-c*b u)^2/b u
    have he := hp u
    field_simp
    ring

end Ordered
end Visibility

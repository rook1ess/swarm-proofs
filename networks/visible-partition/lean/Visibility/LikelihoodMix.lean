module
public import Visibility.CubicKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}


def mix (x : L → ℝ) (u : Msg L) := ∑ i, u.val i * x i

def quotient (x y : L → ℝ) (u : Msg L) := mix x u / mix y u

def jensen (x y : L → ℝ) (u : Msg L) :=
  (∑ i, u.val i * intensityKL (x i) (y i)) - intensityKL (mix x u) (mix y u)

def deviation (x y : L → ℝ) (u : Msg L) (m : ℝ) :=
  ∑ i, u.val i * (y i * intensityKL (x i/y i) m)

theorem mix_eq (x : L → ℝ) (u : Msg L) : mix x u = linearTest x u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mix_pos (hx : ∀ i, 0 < x i) (u : Msg L) : 0 < mix x u := by
  obtain ⟨i,hi⟩ := SBM.some_pos u
  exact Finset.sum_pos' (fun j _ => mul_nonneg (u.property.1 _) (hx _).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (hx _)⟩

theorem quotient_pos (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L) :
    0 < quotient x y u := div_pos (mix_pos hx u) (mix_pos hy u)

theorem quotient_mass (hy : ∀ i, 0 < y i) (x : L → ℝ) (u : Msg L) :
    quotient x y u * mix y u = mix x u := div_mul_cancel₀ _ (mix_pos hy u).ne'

theorem deviation_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    b * intensityKL (a/b) m =
    intensityKL a b - a * log m + b * (m-1) := by
  rw [intensityKL,intensityKL,log_div ha.ne' hb.ne']
  field_simp
  ring

theorem deviation_eval (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L)
    (m : ℝ) :
    deviation x y u m = jensen x y u + mix y u * intensityKL (quotient x y u) m := by
  rw [jensen,quotient,deviation_split (mix_pos hx u) (mix_pos hy u) m]
  simp only [deviation,deviation_split (hx _) (hy _) m,mul_add,mul_sub,← mul_assoc,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mix,Finset.sum_mul]
  ring

end Walk
end Visibility

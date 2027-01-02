module

public import Astra.GridIndex

@[expose] public section
noncomputable section
namespace Astra.Grid
open FiniteLaw

variable {B X η : ℝ} {m j k : ℕ} [NeZero m] (g : ℕ → ℝ)

def span (k i : ℕ) := g (i+k)-g (i-k)
def center (m j : ℕ) [NeZero m] := av m (fun z => g (index m j z))
def scatter (m j : ℕ) [NeZero m] := av m (fun z => (g (index m j z)-center g m j)^2)

structure Curve (g : ℕ → ℝ) (B : ℝ) : Prop where
  mono : Monotone g
  bounds : ∀ i, g i ∈ Set.Icc (0:ℝ) B

namespace Curve
variable {g} (h : Curve g B)
include h

theorem span_pos (k i : ℕ) : 0 ≤ span g k i :=
  sub_nonneg.mpr (h.mono (by omega))

theorem span_mono {k l : ℕ} (hk : k ≤ l) (i : ℕ) : span g k i ≤ span g l i :=
  sub_le_sub (h.mono (by omega)) (h.mono (by omega))

theorem center_range (m j : ℕ) [NeZero m] : center g m j ∈ Set.Icc (0:ℝ) B :=
  expect_interval (law m) fun z => h.bounds (index m j z.val)

theorem center_distance (m j : ℕ) [NeZero m] (i : ℕ) : |g i-center g m j| ≤ B := by
  obtain ⟨ha,hb⟩ := h.bounds i
  obtain ⟨hc,hd⟩ := h.center_range m j
  rw [abs_le]
  constructor <;> linarith

theorem span_shift (hj : 0 < j) (hm : j ≤ m) (k : ℕ) :
    let f := fun z => g (index m j z)-center g m j
    ∃ a : ℤ, |(a:ℝ)| ≤ (3*k/j)*m ∧
      (∀ z, f (z-a) ≤ f (z+a)) ∧
      ∀ z ∈ box m, span g k (index m j z) ≤ f (z+a)-f (z-a) := by
  intro f
  obtain ⟨a,ha,he,hs⟩ := index_shift m j hj hm k
  refine ⟨a,he,fun z => sub_le_sub (h.mono (index_mono _ _ (by omega : z-a ≤ z+a))) le_rfl,?_⟩
  intro z hz
  unfold f
  rw [sub_sub_sub_cancel_right]
  exact sub_le_sub (h.mono (hs z hz).2) (h.mono (hs z hz).1)

theorem span_mean (hj : 0 < j) (hm : j ≤ m) (hx : 0 ≤ X) (hv : scatter g m j ≤ X^2)
    (hk : 3*k ≤ j) :
    av m (fun z => span g k (index m j z)) ≤
      1024*(3*k/j)*(48*X+2304*(3*k/j)^4*B) := by
  obtain ⟨a,ha,_,he⟩ := h.span_shift hj hm k
  refine le_trans ?_ (gap_mean hx hv (fun z => h.center_distance m j _) ha ⟨by positivity,?_⟩)
  · exact expect_mono _ fun z => he z.val z.property
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

theorem span_square (hj : 0 < j) (hm : j ≤ m) (hv : scatter g m j ≤ X^2)
    (hk : 3*k ≤ j) (hη : η ∈ Set.Ioc (0:ℝ) 1) :
    av m (fun z => span g k (index m j z)^2) ≤
      2048*(η*X^2+2304*((3*k/j)/η)^8*B^2) := by
  obtain ⟨a,ha,hf,he⟩ := h.span_shift hj hm k
  refine le_trans ?_ (gap_square hv (fun z => h.center_distance m j _) hf ha ⟨by positivity,?_⟩ hη)
  · exact expect_mono _ fun z => pow_le_pow_left₀ (h.span_pos _ _) (he z.val z.property) 2
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

end Curve
end Astra.Grid

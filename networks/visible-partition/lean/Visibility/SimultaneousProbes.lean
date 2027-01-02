module
public import Visibility.MarkComponents

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [Nonempty L] [DecidableEq L] [Nonempty I] (H : I → Side L Y) {T U : ℝ}
universe v

theorem uniform_weight (I : Type*) [Fintype I] [Nonempty I] (i : I) :
    0 < (uniform I).weight i := by change 0 < (Fintype.card I:ℝ)⁻¹;positivity

def allMarks := mixture (uniform_weight I) (fun i => boost (H i))

theorem width_nonneg (ha : 0 ≤ T) (hs : 0 < d) (hz : d ≤ t) :
    0 ≤ width P W V T t d := by
  rw [width,← trace_info,← trace_info]
  exact sub_nonneg.mpr (trace_order P W W V ha (sub_nonneg.mpr hz) (by linarith))

theorem rate_nonneg (ha : 0 ≤ T) (hs : 0 < d) (hz : d ≤ t) :
    0 ≤ windowRate T d (width P W V T t d) := by
  have h := width_nonneg P W V ha hs hz
  unfold windowRate;positivity

include hd hw in
theorem simultaneous_probes (hD : 0 ≤ D) (ht : 0 < T) (hu : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ T →
      ∀ {A : Type v} [Fintype A] (S : Side L A), MomentBound S D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let G := baseData M S sm (fun a j => (hw a j).2)
      let R := site (allMarks H) n
      ∑ i, mixedVariance (M.iid n) G R (site (boost (H i)) n) n z ≤
        C * windowRate n s (width (M.iid n) R G n z s) := by
  classical
  let p := uniform_weight I
  let F := fun i => boost (H i)
  have hh (i : I) := contains_mark p F i
  choose C hC he using fun i => component_variance M hd hw (H i)
    (mixture (remainder_full p i) F) (allMarks H) (hh i) hD ht hu hb
  refine ⟨∑ i, C i,Finset.sum_pos (fun _ _ => hC _) Finset.univ_nonempty,?_⟩
  intro n _ t sm ht' A _ S hS z s hs hz hz' G R
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => he i n t sm ht' S hS z s hs hz hz'

end MarkFlow
end Visibility

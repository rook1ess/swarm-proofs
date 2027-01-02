module
public import Visibility.WalkLoss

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

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)

variable (hx : K x = x) (hy : K y = y) {w u v : Msg L}


def zeros (μ ν : Law L) := {v | probeGap M μ ν v = 0}

variable (hB : Bridge M t b K) (hD : D = x.val ∨ D = y.val)

include hd hw hR ht ho he hx hy hB hD

theorem path_exchange :
    Walk.Exchange M (carrier M d b K x y) (zeros M x.val y.val) (meanLaw M hR.cont x y) D where
  left := mean_law_prior M hR.cont x y
  right := by rcases hD with rfl|rfl; exact x.property; exact y.property
  source := carrier_mean M hd ho hR.cont
  target := by
    rcases hD with rfl|rfl
    · exact carrier_left M ho hx
    exact carrier_right M ho hy
  insert := fun _ _ hu hv => carrier_insert M hd hw hR ht he hB hx hy hu hv
  reflect := fun _ _ ha hu => zero_attach M hd hw hR ht he hx hy hu ha
  logs := fun _ _ hu hv => slot_match M hd hw hR ht ho he hx hy hB hu hv hD

theorem path_entropy (hz : probeGap M x.val y.val u = 0)
    (hv : v ∈ carrier M d b K x y) (k : ℕ) :
    (∫ p, Λ (Walk.value M p u v) ∂draws (meanLaw M hR.cont x y) k) =
    ∫ p, Λ (Walk.value M p u v) ∂draws D k :=
  Walk.same_entropy M (path_exchange M hd hw hR ht ho he hx hy hB hD) k hz hv

theorem path_gradient (hz : probeGap M x.val y.val u = 0)
    (hv : v ∈ carrier M d b K x y) (k : ℕ) (a c : Msg L) :
    (∫ p, Walk.value M p a c * log (Walk.value M p u v) ∂draws (meanLaw M hR.cont x y) k) =
    ∫ p, Walk.value M p a c * log (Walk.value M p u v) ∂draws D k :=
  Walk.same_cross M (path_exchange M hd hw hR ht ho he hx hy hB hD) k a c hz hv

theorem path_loss (hr : w ∈ carrier M d b K x y) (hi : Interior w)
    (hu : u ∈ carrier M d b K x y) (hv : v ∈ carrier M d b K x y) (k : ℕ) :
    (∫ p, Walk.loss M p w u v ∂draws (meanLaw M hR.cont x y) k) =
    ∫ p, Walk.loss M p w u v ∂draws D k :=
  Walk.same_loss M (path_exchange M hd hw hR ht ho he hx hy hB hD) k
    (carrier_zero M hw hR ht he hr) hu hv
    (monochrome M hd hw hR ht ho he hB hx hy ⟨w,hr,hi⟩)

end Leaf
end Visibility

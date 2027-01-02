module
public import Visibility.PinGradient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin Astra.Binary GraphKL
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {t b : ℝ}

def network (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    Side (Labels n L) (Graph n) where
  kernel := M.channel t
  base := reference (Edge n) (t/n)
  positive := M.graph_positive sm hu
  full := null_pos sm.domain

theorem network_info (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    (M.network sm hu).info = M.rawD (n := n) t := by
  funext P
  rw [rawD,price_eq _ sm.domain,← Model.channel_eq]
  rfl

end SBM

namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] [DecidableEq L] {n m : ℕ} [NeZero n]
    (W : Side L Y) (M : SBM L) {t b d : ℝ}

def graphPrice (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  (W.column n).info Q + condition (W.column n).kernel (M.rawD t) Q

def density (t : ℝ) (m n : ℕ) [NeZero n] :=
  randomPins (uniform (Fin n)) (SBM.labelsAt n) m (W.graphPrice M t) (M.iid n) / n

def derivative (t : ℝ) (m n : ℕ) [NeZero n] :=
  sample (uniform (Fin n)) (SBM.labelsAt n) (M.iid n) (W.column n).kernel m (M.rawG t) / (n:ℝ)^2

def observe (t : ℝ) (m : ℕ) (F : Eval (Labels n L)) :=
  sample (uniform (Fin n)) (SBM.labelsAt n) (M.iid n) (W.column n).kernel m
    (condition (M.channel t) F)

omit [DecidableEq L] [NeZero n] in
theorem graphPrice_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    W.graphPrice M t = ((W.column n).append (M.network sm hu)).info := by
  funext Q
  rw [graphPrice,append_info,M.network_info]

theorem observe_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (m : ℕ) (F : Eval (Labels n L)) :
    W.observe M t m F = sample (uniform (Fin n)) (SBM.labelsAt n) (M.iid n)
      ((W.column n).append (M.network sm hu)).kernel m F := by
  rw [observe,sample,sample,condition_pins,condition_pins]
  have he : condition ((W.column n).append (M.network sm hu)).kernel F =
      condition (W.column n).kernel (condition (M.channel t) F) :=
    funext fun Q => append_condition (W.column n) (M.network sm hu) Q F
  rw [he]

theorem density_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (m : ℕ) :
    HasDerivAt (fun s => W.density M s m n) (W.derivative M t m n) t := by
  let p := uniform (Fin n)
  let V := SBM.labelsAt (L := L) n
  let K := (W.column n).kernel
  have he (Q : FiniteLaw (Labels n L)) :
      HasDerivAt (fun s => W.graphPrice M s Q)
        ((n:ℝ)⁻¹ * condition K (M.rawG t) Q) t := by
    unfold condition
    rw [← expect_mul_left]
    apply HasDerivAt.const_add
    apply expect_deriv
    intro y
    rw [← div_eq_inv_mul]
    exact M.raw_deriv sm hu _
  have h := (pins_deriv p V (M.iid n) (F := W.graphPrice M)
    (G := fun Q => (n:ℝ)⁻¹ * condition K (M.rawG t) Q) he m).div_const (n:ℝ)
  rw [pins_mul,← condition_pins,← div_eq_inv_mul,div_div,← sq]
    at h
  exact h

theorem derivative_error (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hm : 0 < m) :
    |W.derivative M t m n - W.observe M (n := n) t m (fun Q => M.H (SBM.emp Q))| ≤
      SBM.slopeCost (L := L) d b t m n := by
  rw [derivative,observe,sample,sample,condition,condition,← expect_div,← expect_sub]
  apply abs_expect_le
  intro y
  rw [← condition_pins]
  exact M.gradient_error hd sm hw hm _

end Side
end Visibility

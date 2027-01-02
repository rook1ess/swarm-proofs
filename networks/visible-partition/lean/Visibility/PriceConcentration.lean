module
public import Visibility.Decorated

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary
variable {L Y : Type*} [Fintype L] [Fintype Y] {n : ℕ} (W : Side L Y) (M : SBM L)
    {t T b d D : ℝ}

def dispersion (P : FiniteLaw L) := W.deviation P (W.info P)

theorem dispersion_ineq (P : FiniteLaw L) :
    W.dispersion P ^ 2 ≤ (P.output W.kernel).covariance (W.score P) (W.score P) := by
  rw [covariance_centered,score_mean]
  apply (sq_expect_le_expect_sq _ _).trans_eq
  simp only [sq_abs]
  simp only [sq]

theorem data_variance (hn : 0 < (n:ℝ)) (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hD : 0 < D) (h : ∀ a y, |W.direct a y| ≤ D) :
    let c := 2*(D+GraphKL.width d b)
    let A := W.data M sm (fun a i => (hw a i).2)
    A.dispersion (M.iid n) ^ 2 ≤ n * (t*b*c^2 + (t*b*c+c)^2) := by
  intro c A
  have hc : 0 ≤ c := by have := GraphKL.width_pos hd sm.hpos; unfold c; positivity
  let f := A.score (M.iid n)
  have hvar := (W.decorated M).joint_variance hn sm
    (fun a i => (hw a.1 i.1).2) hc
    (W.data_changes M hd hd' sm hw hD h (M.iid n))
  apply (A.dispersion_ineq (M.iid n)).trans
  rw [covariance] at hvar ⊢
  rw [W.data_mean M sm (fun a i => (hw a i).2) f,
    W.data_mean M sm (fun a i => (hw a i).2) (fun z => f z * f z)] at hvar
  exact hvar

theorem data_concentration (_hT : 0 < T) (hd : 0 < d) (hd' : d ≤ 1) (hb : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (_ : 0 < (n:ℝ)) (t : ℝ) (_ : 0 < t) (_ : t ≤ T)
      (sm : Small (t/n) b),
      (W.data M sm (fun a i => (hw a i).2)).dispersion (M.iid n) ≤ √n*C := by
  obtain ⟨D,hD,h⟩ := W.direct_bound
  let c := 2*(D+GraphKL.width d b)
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 < c := by have := GraphKL.width_pos hd hb'; unfold c; positivity
  refine ⟨√(T*b*c^2+(T*b*c+c)^2),sqrt_nonneg _,?_⟩
  intro n hn t ht ht' sm
  rw [← sqrt_mul (Nat.cast_nonneg n)]
  apply le_trans (le_abs_self _) _
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  apply (W.data_variance M hn hd hd' sm hw hD h).trans
  change (n:ℝ)*(t*b*c^2+(t*b*c+c)^2) ≤ _
  gcongr

end Side
end Visibility

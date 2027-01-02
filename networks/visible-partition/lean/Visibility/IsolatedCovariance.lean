module
public import Visibility.IsolatedStar
public import Visibility.RecoilCovariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [NeZero n] in
theorem isolated_weight (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) {z : ℝ} (hz : |z| ≤ 1) :
    (ρ*exp (-(t*b)))^2*z^2 ≤
      2*(ρ*exp (-(t*b)))*(M.listMass t Q (nilList n)*z^2)+isolationCost M t Q := by
  let c := ρ*exp (-(t*b))
  have hc : 0 < c := by unfold c; positivity
  have h (a) : c^2*z^2 ≤
      2*c*(M.listed t a Q (nilList n)*z^2)+Q.expect (isolationLoss M t a) := by
    have he := star_floor M ht hd hw hρ a (kids Q (nilList n))
    rw [pow_zero,mul_one,null_star] at he
    rw [← mul_assoc]
    exact (recover_square hc.le (x := M.listed t a Q (nilList n)) he hz).trans
      (add_le_add le_rfl (listed_loss M t Q a))
  have : Nonempty L := M.inhabited
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => h a
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at hs
  have hu : 1 ≤ (Fintype.card L:ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ c^2*z^2) hu).trans hs

def couple (g h : Labels n L → ℝ) (P : FiniteLaw (Labels (n+1) L)) :=
  P.covariance (g ∘ remaining) (h ∘ remaining) ^ 2

omit [DecidableEq L] [NeZero n] in
theorem couple_mark (Q : FiniteLaw (Labels n L)) {g h : Labels n L → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hh : ∀ x, h x ∈ Set.Icc (0:ℝ) 1)
    (P : FiniteLaw (Labels (n+1) L)) :
    Q.covariance g h ^ 2 ≤
    2*condition (W.atLabel 0).kernel (couple g h) P +
    6*(W.markRisk Q (fun x => g x*h x) P + W.markRisk Q g P + W.markRisk Q h P) := by
  let K := (W.atLabel (0 : Fin (n+1))).kernel
  have he := expect_mono (P.output K) fun y => cov_change Q hg hh (P.posterior K y)
  simp only [expect_const,expect_add,expect_mul_left] at he
  exact he

omit [NeZero n] in
theorem isolated_couple (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (Q : FiniteLaw (Labels n L)) {g h : Labels n L → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ x, h x ∈ Set.Icc (0:ℝ) 1) :
    (ρ*exp (-(t*b)))^2*Q.covariance g h ^ 2 ≤
      4*(ρ*exp (-(t*b)))*(M.listMass t Q (nilList n) *
        condition (W.atLabel 0).kernel (couple g h) (M.after t Q (neighbors (nilList n))))+
      109*isolationCost M t Q := by
  have he := isolated_weight M ht hd hp hw hρ Q (unit_cov Q hg hh)
  have hr := mul_le_mul_of_nonneg_left (W.couple_mark Q hg hh (M.after t Q (neighbors (nilList n))))
    (mul_nonneg (show 0 ≤ 2*(ρ*exp (-(t*b))) by positivity)
      (M.listed_nonneg sm (fun a i => (hw a i).2) Q (nilList n)))
  have h₁ := W.isolated_risk M sm ht hd hp hw hρ Q hg
  have h₂ := W.isolated_risk M sm ht hd hp hw hρ Q hh
  have h₃ := W.isolated_risk M sm ht hd hp hw hρ Q (fun x => unit_product (hg x) (hh x))
  linarith only [he,hr,h₁,h₂,h₃]

end Side
end Visibility

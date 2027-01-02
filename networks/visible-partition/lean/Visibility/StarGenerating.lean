module
public import Visibility.HoldoutLaw
public import Visibility.MarkPrediction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace Holdout
variable {k : ℕ}

def pgf (h : Mark (Fin k)) (r : ℝ) (y : Obs (Fin k)) :=
  ∏ i, if y i then 1-r*h.val i else 1

theorem pgf_interval (h : Mark (Fin k)) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (y : Obs (Fin k)) : pgf h r y ∈ Set.Icc (0:ℝ) 1 := by
  have hs (i) : r*h.val i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hr.1 (h.property i).1,
      (mul_le_of_le_one_left (h.property i).1 hr.2).trans (h.property i).2⟩
  have hl (i) : 0 ≤ if y i then 1-r*h.val i else 1 := by split <;> linarith [(hs i).2]
  refine ⟨Finset.prod_nonneg fun i _ => hl i,?_⟩
  apply le_trans _ (Finset.prod_const_one (s := Finset.univ (α := Fin k))).le
  exact Finset.prod_le_prod₀ (fun i _ => hl i) (fun i _ => by split <;> linarith [(hs i).1])

theorem product_exp {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) (p : Fin k → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) d) :
    |(∏ i, (1-p i)) - Real.exp (-(∑ i, p i))| ≤ k*(2*d^2) := by
  let z : Fin 0 → Fin k := Fin.elim0
  have hl i := (hp i).2.trans hd'
  have hv := Star.vacuum_pos p hl z
  have hu := Real.log_nonpos hv.le (Star.vacuum_le p (fun i => (hp i).1) hl z)
  have he := exp_lip_below hu (neg_nonpos.mpr (Finset.sum_nonneg
    (s := Finset.univ) (f := p) (fun i _ => (hp i).1)))
  rw [Real.exp_log hv,Real.exp_zero,one_mul,sub_neg_eq_add] at he
  have hf := Star.vacuum_control p hd (fun i => (hp i).1) (fun i => (hp i).2) hd' z
  simpa [Star.vacuum,Star.occupied] using he.trans hf

end Holdout

namespace SBM
open Holdout
variable {L : Type*} [Fintype L] (M : SBM L) {k : ℕ} [NeZero k] {s b r : ℝ}

theorem star_pgf (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (hr : r ∈ Set.Icc (0:ℝ) 1) (a : L) (x : Labels k L) :
    |(M.fan s a x).expect (pgf h r) - Real.exp (-(r*s*M.intensity h x a))| ≤
      2*s^2*b^2/k := by
  let p := fun i => s/k * M.kernel a (x i)
  let z := fun i => p i * (r*h.val i)
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hp (i) : p i ∈ Set.Icc (0:ℝ) (s/k*b) :=
    ⟨(mul_pos sm.pos (M.positive _ _)).le,mul_le_mul_of_nonneg_left (hu a _) sm.pos.le⟩
  have hz (i) : z i ∈ Set.Icc (0:ℝ) (s/k*b) :=
    ⟨mul_nonneg (hp i).1 (mul_nonneg hr.1 (h.property i).1),
      (mul_le_of_le_one_right (hp i).1 ((mul_le_of_le_one_left
        (h.property i).1 hr.2).trans (h.property i).2)).trans (hp i).2⟩
  have he : (M.fan s a x).expect (pgf h r) = ∏ i, (1-z i) := by
    apply (expect_pi_product (fun i => coin (p i))
      (fun i y => if y then 1-r*h.val i else 1)).trans
    apply Finset.prod_congr rfl
    intro i _
    rw [coin_mean (show p i ∈ Set.Icc (0:ℝ) 1 from
      ⟨(hp i).1,(hp i).2.trans (sm.sparse.trans (by norm_num))⟩)]
    simp [z]
    ring
  have hh : (∑ i, z i) = r*s*M.intensity h x a := by
    rw [intensity,expect_uniform,Fintype.card_fin,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by unfold z p; ring
  rw [he,← hh]
  apply (product_exp (mul_pos sm.pos sm.hpos).le sm.sparse z hz).trans_eq
  field_simp

end SBM
end Visibility

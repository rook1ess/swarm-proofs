module
public import Visibility.MarkVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

variable (M : SBM L) (W : Side L Y) {s : ℕ → ℝ}

theorem variance_bound (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    (joint M W (s n) n).expect (fun z =>
      (score M W (s n) n z.1.2 z.2 - averageScore M W (s n) n)^2) ≤ n*C := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨D,hD,h⟩ := W.direct_bound
  have hw' (a i) : M.kernel a i ∈ Set.Icc (min d 1) b :=
    ⟨(min_le_left ..).trans (hw a i).1,(hw a i).2⟩
  have hd' := lt_min hd zero_lt_one
  let c := 4*GraphKL.width (min d 1) b + 2*D
  have hc : 0 < c := by have := GraphKL.width_pos hd' (zero_lt_one.trans_le hb); unfold c; positivity
  have hb' := zero_lt_one.trans_le hb
  refine ⟨(t+1)*b*c^2+((t+1)*b*c+c)^2,by positivity,?_⟩
  filter_upwards [SBM.small_eventually (show 0 < t+1 by positivity) hb,
    hs.eventually_lt_const (show t < t+1 by linarith),hs.eventually_const_lt ht] with n hn hu hl
  have sm := hn.2.reduce (div_pos hl hn.1) (div_le_div_of_nonneg_right hu.le hn.1.le)
  apply (score_variance M W hd' (min_le_right ..) sm hw' hD h hn.1).trans
  change (n:ℝ)*(s n*b*c^2+(s n*b*c+c)^2) ≤ _
  gcongr

theorem small_cost [DecidableEq L] (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hz : energy f (M.rightLaw t).val = 0)
    (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (he : 0 < ε) :
    ∃ α : ℝ, ∃ ha : Allowed α f, 0 < α ∧ α*B ≤ 1/2 ∧
      ∀ᶠ n : ℕ in atTop, averageScore M (test ha) (s n) n ≤ n*α^2*ε := by
  let q := ε/(2*B)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨D,hD,h⟩ := M.sparse_invisible f ht hs hz hq
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  let p := min 1 (q/(B*D))
  have hp : 0 < p := lt_min zero_lt_one (by positivity)
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,min_le_left ..⟩
  let k := 1/(2*B)
  have hk : 0 < k := by unfold k; positivity
  have heq : k*B = 1/2 := by unfold k;field_simp
  have hh : Allowed k f := by
    intro a
    rw [abs_mul,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (hf a) hk.le).trans_eq heq
  refine ⟨p*k,hh.thin hp',mul_pos hp hk,?_,?_⟩
  · rw [mul_assoc,heq]; linarith [hp'.2]
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hsmall : B*D*p ≤ q :=
    (le_div_iff₀' (by positivity : 0 < B*D)).mp (min_le_right ..)
  have hb : B * (q+B*D*p) ≤ ε := by
    have hr : 2*B*q = ε := by unfold q;field_simp
    nlinarith [mul_le_mul_of_nonneg_left hsmall hB.le]
  apply (cost_mean M (hh.thin hp') hB hf (s n) n).trans
  rw [joint,expect_bind]
  refine (mul_le_mul_of_nonneg_left (random_mask M (Nat.cast_pos.mpr hn') hB hf hq hn hh hp' _)
    (by positivity)).trans ?_
  exact le_trans (le_of_eq (show (p*k)^2*B*(n*(q+B*D*p)) = n*(p*k)^2*(B*(q+B*D*p)) by ring))
    (mul_le_mul_of_nonneg_left hb (by positivity))

end NoisyBit
end Visibility

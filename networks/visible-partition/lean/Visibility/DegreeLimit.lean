module
public import Visibility.Isolation
public import Visibility.Quotient
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Function Real

variable {L : Type*} [Fintype L] {n : ℕ}

/-- Product moment over a vertex set with one excluded index. -/
theorem deleted_prod (p : FiniteLaw L) (i : Fin n) (f : L → ℝ) :
    (FiniteLaw.pi fun _ : Fin n => p).expect
      (fun x => ∏ j ∈ Finset.univ.erase i, f (x j)) = (p.expect f)^(n-1) := by
  let g := fun j a => if j = i then (1 : ℝ) else f a
  have h1 (x : Fin n → L) : (∏ j ∈ Finset.univ.erase i, f (x j)) = ∏ j, g j (x j) := by
    rw [← Finset.prod_erase _ (a := i) (f := fun j => g j (x j)) (by simp [g])]
    exact Finset.prod_congr rfl fun j hj => by simp [g,(Finset.mem_erase.mp hj).1]
  simp only [h1]
  rw [expect_pi_product _ g,← Finset.prod_erase _ (a := i) (f := fun j => p.expect (g j))
    (by simp [g])]
  have hh : (∏ j ∈ Finset.univ.erase i, p.expect (g j)) =
      ∏ _j ∈ Finset.univ.erase i, p.expect f := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [g,(Finset.mem_erase.mp hj).1]
  rw [hh,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]

theorem tagged_product (p : FiniteLaw L) (i : Fin n) (f : L → ℝ) (g : L → L → ℝ) :
    (FiniteLaw.pi fun _ : Fin n => p).expect
      (fun x => (∏ j ∈ Finset.univ.erase i, g (x i) (x j)) * f (x i)) =
    p.expect (fun a => (p.expect (g a))^(n-1)*f a) := by
  rw [← average_invariant (fun _ : Fin n => p) i]
  unfold average
  rw [swap_expect]
  apply expect_congr
  intro a
  have he (x : Labels n L) :
      (∏ j ∈ Finset.univ.erase i, g a (update x i a j)) =
      ∏ j ∈ Finset.univ.erase i, g a (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [update_self,he,expect_mul_right,deleted_prod]

theorem sparse_limit (d : ℝ) :
    Tendsto (fun n : ℕ => (1-d/n)^(n-1)) atTop (𝓝 (exp (-d))) := by
  have h0 : Tendsto (fun n : ℕ => 1 + -d / n) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (-d)).const_add 1
  have h := (tendsto_one_add_div_pow_exp (-d)).div h0 one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),h0.eventually_ne one_ne_zero] with n hn he
  simp only [Pi.div_apply]
  rw [div_eq_iff he]
  simp only [neg_div,← sub_eq_add_neg,← pow_succ,Nat.sub_add_cancel hn]

namespace SBM
variable (M : SBM L) {t : ℝ}

def isoLimit (f : L → ℝ) (s : ℝ) :=
  M.prior.expect (fun a => exp (-(s * M.degree a))*f a)

theorem iso_identity (f : L → ℝ) (hn : (0:ℝ) < n)
    (h : ∀ x : Labels n L, ∀ e, M.rate t x e ∈ Set.Icc (0 : ℝ) 1) :
    (M.joint n t).expect (signedSum f (isolate n)) / n =
      M.prior.expect (fun a => (1-t*M.degree a/n)^(n-1)*f a) := by
  let g := fun a b => 1 - t*M.kernel a b/n
  have hh (a) : M.prior.expect (g a) = 1 - t*M.degree a/n := by simp [g,degree]
  have he (i : Fin n) :
      (M.joint n t).expect (fun z => (isolate n z.2 i).val * f (z.1 i)) =
      M.prior.expect (fun a => (1-t*M.degree a/n)^(n-1)*f a) := by
    rw [Model.joint,expect_bind]
    simp only [expect_mul_right,M.isolate_given _ _ (h _)]
    exact (tagged_product M.prior i f g).trans (by simp only [hh])
  unfold signedSum
  rw [expect_fintype_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn.ne'

theorem iso_limit (ht : 0 < t) (f : L → ℝ) :
    Tendsto (fun n => (M.joint n t).expect (signedSum f (isolate n)) / (n:ℝ))
      atTop (𝓝 (M.isoLimit f t)) := by
  have h : Tendsto (fun n : ℕ =>
      M.prior.expect (fun a => (1-t*M.degree a/n)^(n-1)*f a)) atTop (𝓝 (M.isoLimit f t)) := by
    unfold isoLimit expect
    exact tendsto_finsetSum _ fun a _ =>
      ((sparse_limit (t*M.degree a)).mul_const (f a)).const_mul _
  apply h.congr'
  filter_upwards [M.eventually_valid ht.le,eventually_gt_atTop (0:ℕ)] with n hn hnp
  exact (M.iso_identity f (Nat.cast_pos.mpr hnp) hn).symm

theorem iso_high (ht : 0 < t) {f : L → ℝ} (he : M.isoLimit f t ≠ 0) : M.High t f := by
  obtain ⟨B,hB,hf⟩ := bounded f
  exact M.high_of_signed ht isolate (d := 4*B) (by positivity)
    (isolate_changes hB.le hf) (M.iso_limit ht f) he

end SBM
end Visibility

module
public import Visibility.Degrees

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Function

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
  (M : SBM L) (π : Grouping L C) {n : ℕ} {f : L → ℝ}

def Twins : Prop := ∀ a b, π.val a = π.val b → M.kernel a = M.kernel b

omit [Fintype C] in
theorem twins_equitable (h : M.Twins π) : M.Equitable π := by
  intro a b he c
  unfold row
  rw [h a b he]

theorem twins_kernel (h : M.Twins π) (a b : L) :
    (M.quotient π).kernel (π.val a) (π.val b) = M.kernel a b := by
  rw [M.quotient_row π (M.twins_equitable π h), ← M.row_eq]
  apply M.within_const
  intro i hi
  rw [M.symmetric a i,h i b hi,M.symmetric b a]

theorem twins_channel (h : M.Twins π) (t : ℝ) (x : Labels n L) :
    M.channel t x = (M.quotient π).channel t (π.val ∘ x) := by
  simp only [Model.channel,Model.rate,comp_apply,M.twins_kernel π h]

theorem twins_law (h : M.Twins π) (t : ℝ) (n : ℕ) :
    M.law n t = (M.quotient π).law n t := by
  have hv : push M.prior π.val = M.coarsePrior π := by
    apply weights_ext
    intro c
    apply Finset.sum_congr rfl
    intro a _
    by_cases he : π.val a = c <;> simp [part,he]
  have hw : push (M.iid n) (fun x => π.val ∘ x) = (M.quotient π).iid n := by
    refine (push_product (fun _ : Fin n => M.prior) (fun _ => π.val)).trans ?_
    simp only [hv]
    rfl
  apply weights_ext
  intro g
  rw [Model.law,Model.law,← hw]
  simp only [output,push_mean,M.twins_channel π h]

theorem cancel_hidden (hf : ∀ c, M.classMean π c f = 0) (i : Fin n)
    (F : Labels n L → ℝ) (h : ∀ x a b, π.val a = π.val b →
      F (update x i a) = F (update x i b)) :
    (M.iid n).expect (fun x => f (x i) * F x) = 0 := by
  have he (x : Labels n L) :
      M.prior.expect (fun a => f (update x i a i) * F (update x i a)) = 0 := by
    let g := fun c => F (update x i (surjInv π.property c))
    have hh (a) : F (update x i a) = g (π.val a) :=
      h x _ _ (surjInv_eq π.property _).symm
    simp only [update_self,hh,expect,← mul_assoc,M.sum_classes π f g,hf,zero_mul,
      Finset.sum_const_zero]
  rw [Model.iid,← average_invariant (fun _ : Fin n => M.prior) i]
  refine Eq.trans ?_ ((M.iid n).expect_const 0)
  exact expect_congr _ he

theorem offdiag (h : M.Twins π) (hf : ∀ c, M.classMean π c f = 0)
    (t : ℝ) (x : Score n) {i j : Fin n} (hij : i ≠ j) :
    (M.joint n t).expect (fun z => ((x z.2 i).val*f (z.1 i)) *
      ((x z.2 j).val*f (z.1 j))) = 0 := by
  let F := fun y : Labels n L =>
    (M.channel t y).expect fun g => (x g i).val * ((x g j).val*f (y j))
  have hh (y a b) (he : π.val a = π.val b) :
      F (update y i a) = F (update y i b) := by
    have hh' : π.val ∘ update y i a = π.val ∘ update y i b := by
      funext k
      by_cases hk : k = i <;> simp [hk,he]
    unfold F
    rw [M.twins_channel π h,M.twins_channel π h t (update y i b),hh']
    simp only [update_of_ne hij.symm]
  rw [Model.joint,expect_bind,← M.cancel_hidden π hf i F hh]
  apply expect_congr
  intro y
  unfold F
  rw [← expect_mul_left]
  exact expect_congr _ fun g => by ring

theorem twin_gain (h : M.Twins π) (hf : ∀ c, M.classMean π c f = 0)
    {B : ℝ} (hb : ∀ a, |f a| ≤ B) (t : ℝ) (x : Score n) (hn : 0 < (n : ℝ)) :
    M.gain t f x ^ 2 ≤ B^2/n := by
  let w := fun (z : Sample n L) (i : Fin n) => (x z.2 i).val * f (z.1 i)
  have h2 (i j : Fin n) : (M.joint n t).expect (fun z => w z i * w z j) ≤
      if i = j then B^2 else 0 := by
    split
    · rename_i he
      subst j
      apply le_trans _ ((M.joint n t).expect_const _).le
      apply expect_mono
      intro z
      rw [← sq,← sq_abs (w z i)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold w
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (score_le _ _ _)).trans (hb _)
    · rename_i he
      exact (M.offdiag π h hf t x he).le
  have H : (M.joint n t).expect (fun z => signedSum f x z ^ 2) ≤ (n:ℝ)*B^2 := by
    have he (z) : signedSum f x z ^ 2 = ∑ i, ∑ j, w z i * w z j := by
      simp only [signedSum,sq,Finset.sum_mul,Finset.mul_sum,w]
      exact Finset.sum_comm
    simp only [he,expect_fintype_sum]
    apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j).trans
    simp
  apply ((M.joint n t).sq_expect_le_expect_sq _).trans
  simp only [correlation,sq_abs,div_pow,expect_div]
  apply (div_le_div_of_nonneg_right H (sq_nonneg _)).trans_eq
  field_simp

/-- Conditional-mean-zero directions inside exact twins are invisible for
every density. This conclusion is uniform over graph-only real scores. -/
theorem twins_invisible (h : M.Twins π) (hf : ∀ c, M.classMean π c f = 0)
    (t : ℝ) : M.Invisible t f := by
  obtain ⟨B,_,hB⟩ := bounded f
  intro x
  have hh := (tendsto_natCast_atTop_atTop.const_div_atTop (B^2)).sqrt
  rw [Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => expect_nonneg _ (corr_nonneg f (x n)))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (M.twin_gain π h hf hB t (x n) (Nat.cast_pos.mpr hn))))

end SBM
end Visibility

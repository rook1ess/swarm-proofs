module

public import Astra.CavityPay

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary Signal

variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y]
    {n : ℕ} [NeZero n] {i : Fin n} {S : Sym L} {B : Signal (Labels n L) Y}
    {P : RootPlan L} {t : ℝ} {A : Supply L}
    {k : ℕ} {f : Msg L → ℝ}

namespace PartitionAt
variable (U : PartitionAt S i B P) (s : Small (t/n) S.upper)
  (hf : SampleTest k f)

include s hf in
theorem core_bound (j : P.I) :
    let p := S.model.iid n
    |p.after (U.core t j) (fun r => r.after (S.freshStar i (P.read j).send t)
        (S.rootError P t f i)) -
      p.after (U.standard t) (S.centeredProxy P t f j)| ≤
      ((k:ℝ)+1)*(2*S.cavityLip t/n+(S.starFactor t+S.cavityLip t)*
        (S.replaceCost^P.count j*p.after (U.core t j) S.decorrelation)) := by
  intro p
  have hc := S.cavityLip_pos s
  let G := S.centeredProxy P t f j (n := n)
  have h₁ := U.core_loss t j p G _ (mul_nonneg (by positivity) hc.le) (S.centered_lip P s hf j)
  have h₂ := abs_expect_dom (p.output (U.core t j)) fun y =>
    S.fresh_error P s hf i j _ (U.core_free t j y)
  simp only [expect_mul_left,expect_add,expect_const,expect_sub] at h₂
  apply (abs_sub_le _ (p.after (U.core t j) G) _).trans
  apply (add_le_add h₂ h₁).trans
  have he : 0 ≤ S.starFactor t := mul_nonneg
    (add_nonneg (div_nonneg hc.le S.hr.1.le) (by norm_num)) (Real.sqrt_nonneg _)
  have hp : 0 ≤ p.after (U.core t j) S.decorrelation := after_nonneg _ _ fun _ => Real.sqrt_nonneg _
  have hv := le_mul_of_one_le_left hp (one_le_pow₀ (n := P.count j) S.replaceCost_ge)
  have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg
    (show 0 ≤ (k:ℝ)+1 by positivity) he)
  unfold after p at *
  linarith only [hh]

include U in
theorem identity_standard (t : ℝ) (F : P.I → FiniteLaw (Labels n L) → ℝ)
    (h : ∀ r, P.flags.expect (fun j => F j r) = 0) :
    P.flags.expect (fun j => (S.model.iid n).after (U.standard t) (F j)) = 0 := by
  unfold after
  rw [swap_expect]
  simp only [h,expect_const]

include hf U in
theorem one_vertex (hP : P.Valid S n A) :
    |(S.model.iid n).after (S.data B s).send (S.rootError P t f i)| ≤
      ((k:ℝ)+1)*(2*S.cavityLip t/n+(S.starFactor t+S.cavityLip t)*
        Real.sqrt (S.cavityCost t A.mass*S.gainNoise (S.data B s) 1)) := by
  have hh := U.identity_standard t (S.centeredProxy P t f) (S.centered_zero P t f)
  rw [U.full s,← sub_zero (P.flags.expect _),← hh,← expect_sub]
  apply (P.flags.abs_expect_dom (U.core_bound s hf)).trans
  simp only [expect_mul_left,expect_add,expect_const]
  have hc := S.cavityLip_pos s
  have he : 0 ≤ S.starFactor t := mul_nonneg
    (add_nonneg (div_nonneg hc.le S.hr.1.le) (by norm_num)) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (U.weighted_corr s hP) (add_nonneg he hc.le))) (by positivity)

end PartitionAt

namespace Sym
variable (S : Sym L) (s : Small (t/n) S.upper)

def cavityCharge (B : Signal (Labels n L) Y) (s : Small (t/n) S.upper) (m : ℝ) :=
  2*S.cavityLip t/n+(S.starFactor t+S.cavityLip t)*
    Real.sqrt (S.cavityCost t m*S.gainNoise (S.data B s) 1)

theorem cavity_residual (hP : P.Valid S n A) (hu : ∀ i : Fin n, Nonempty (PartitionAt S i B P))
    (hf : SampleTest k f) :
    (S.model.iid n).after (S.data B s).send (fun r => S.cavityTest P t f r^2) ≤
      ((k:ℝ)+1)*S.cavityCharge B s A.mass := by
  unfold after
  simp_rw [S.root_square P t f]
  rw [swap_expect]
  apply le_trans _ ((uniform (Fin n)).expect_const _).le
  apply expect_mono
  intro i
  exact (le_abs_self _).trans ((hu i).some.one_vertex s hf hP)

end Sym
end Astra

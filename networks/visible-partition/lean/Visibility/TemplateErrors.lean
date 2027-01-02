module
public import Visibility.TableDistance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
variable {j H m : ℕ} {A : Tables} {T U : Template j} {e : Equiv.Perm (Fin j)}

def amp (H : ℕ) := (4/radius H)^(2*H)
def countError (H : ℕ) := amp H * errorSize H
def weightError (H : ℕ) := amp H * countError H
def rateError (H : ℕ) := (weightError H + (countError H + countError H)*H)/(1/(H:ℝ))^2

theorem amp_ge (hH : 0 < H) : 1 ≤ 4/radius H :=
  (one_le_div (radius_pos hH)).mpr ((radius_le _).trans (by norm_num))

theorem amp_pos (hH : 0 < H) : 0 < amp H :=
  pow_pos (zero_lt_one.trans_le (amp_ge hH)) _

theorem countError_nonneg (hH : 0 < H) : 0 ≤ countError H :=
  mul_nonneg (amp_pos hH).le (errorSize_nonneg H)

theorem rateError_nonneg (hH : 0 < H) : 0 ≤ rateError H := by
  have h := countError_nonneg hH
  have ha := amp_pos hH
  unfold rateError weightError
  positivity

theorem joint_size (ht : T.Good A m H) (hu : U.Good A m H) :
    Fintype.card (Fin T.r) + Fintype.card (Fin U.r) ≤ 2*H := by
  rw [Fintype.card_fin,Fintype.card_fin,two_mul]
  exact Nat.add_le_add ht.size hu.size

theorem prop_error (ht : T.Good A m H) (hu : U.Good A m H) (hm : H ≤ m)
    (he : alignment T U H e) (c : Fin j) :
    |(T.model.quotient T.group).prior.weight c - (U.model.quotient U.group).prior.weight (e c)| ≤
      countError H / Real.sqrt m := by
  have h := agreement ht.fit hu.fit hm
  have hq := joint_size ht hu
  have hx := matched_mass (π := T.group.val) (σ := U.group.val) e
    T.model.prior.weight U.model.prior.weight (ht.unit H) (hu.unit H)
    (radius_pos ht.positive) (radius_le H) he (div_nonneg (errorSize_nonneg H) (Real.sqrt_nonneg _))
    (fun l hl => h.one l (hl.trans hq)) c
  rw [T.model.total_prior,U.model.total_prior] at hx
  rw [countError,mul_div_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (amp_ge ht.positive) hq)
    (div_nonneg (errorSize_nonneg H) (Real.sqrt_nonneg _)))

theorem weight_error (ht : T.Good A m H) (hu : U.Good A m H) (hm : H ≤ m)
    (he : alignment T U H e) (c b : Fin j) :
    |(T.model.quotient T.group).edgeWeight c b - (U.model.quotient U.group).edgeWeight (e c) (e b)| ≤
      weightError H / Real.sqrt m := by
  have h := agreement ht.fit hu.fit hm
  have hq := joint_size ht hu
  have hε := div_nonneg (errorSize_nonneg H) (Real.sqrt_nonneg m)
  have hx := matched_block (π := T.group.val) (σ := U.group.val) e
    T.model.edgeWeight U.model.edgeWeight (ht.unit H) (hu.unit H)
    (radius_pos ht.positive) (radius_le H) he hε
    (fun l hl k hk => h.two l (hl.trans hq) k (hk.trans hq)) c b
  rw [T.model.total_block,U.model.total_block] at hx
  have ha := amp_ge ht.positive
  have hb := pow_le_pow_right₀ ha hq
  rw [weightError,countError,mul_div_assoc,mul_div_assoc]
  exact hx.trans (mul_le_mul hb (mul_le_mul_of_nonneg_right hb hε)
    (mul_nonneg (pow_nonneg (zero_le_one.trans ha) _) hε) (amp_pos ht.positive).le)

theorem parent_floor (ht : T.Good A m H) (c : Fin j) :
    1/(H:ℝ) ≤ (T.model.quotient T.group).prior.weight c := by
  obtain ⟨i,hi⟩ := T.group.property c
  change _ ≤ ∑ a, T.model.part T.group c a
  apply le_trans _ (Finset.single_le_sum (f := T.model.part T.group c)
    (fun a _ => T.model.part_nonneg T.group c a) (Finset.mem_univ i))
  simpa only [SBM.part,ite_eq_left hi] using ht.floor i

theorem rate_error (ht : T.Good A m H) (hu : U.Good A m H) (hm : H ≤ m)
    (he : alignment T U H e) (c b : Fin j) :
    |(U.model.quotient U.group).kernel (e c) (e b) - (T.model.quotient T.group).kernel c b| ≤
      rateError H / Real.sqrt m := by
  let P := T.model.quotient T.group
  let Q := U.model.quotient U.group
  have hp := ht.positive
  have hy : |P.prior.weight b| ≤ 1 :=
    (abs_of_pos (P.full _)).le.trans (Pin.weight_le _ _)
  have hx : |Q.prior.weight (e c)| ≤ 1 :=
    (abs_of_pos (Q.full _)).le.trans (Pin.weight_le _ _)
  have hk : |Q.kernel (e c) (e b)| ≤ H :=
    (abs_of_pos (Q.positive _ _)).le.trans (U.model.quotient_bound U.group hu.ceiling _ _)
  have hw := weight_error ht hu hm he c b
  unfold SBM.edgeWeight at hw
  refine (kernel_error (parent_floor ht c) (parent_floor ht b) (by positivity) hy hx hk
    (prop_error ht hu hm he c) (prop_error ht hu hm he b) hw).trans_eq ?_
  unfold rateError
  ring

end RecoveryFit
end Visibility

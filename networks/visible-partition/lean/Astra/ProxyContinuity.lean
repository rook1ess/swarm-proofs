module

public import Astra.CavityAverage

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal Function Binary

theorem compare_coin_vector {I : Type} [Fintype I] [DecidableEq I] {p q : I → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) :
    variation (pi fun i => coin (p i)) (pi fun i => coin (q i)) ≤ 2*∑ i, |p i-q i| := by
  let P := pi fun i => coin (p i)
  let Q := pi fun i => coin (q i)
  let f g := if P.weight g < Q.weight g then (-1:ℝ) else 1
  have he : variation P Q = P.expect f-Q.expect f := by
    unfold expect variation
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    unfold f
    split
    · rename_i h; rw [abs_of_neg (sub_neg.mpr h)]; ring
    · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]; ring
  have hf : Osc f (fun _ => 2) := by
    intro x i a b
    unfold f
    split <;> split <;> norm_num
  rw [he,mul_comm,Finset.sum_mul]
  exact (le_abs_self _).trans (compare_products hp hq hf)

namespace Sym
variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] (S : Sym L)
    {n : ℕ} [NeZero n] {t : ℝ} (s : Small (t/n) S.upper) (H : L → FiniteLaw Y)
    (p q : FiniteLaw (Labels n L))

omit [NeZero n] in
theorem mean_row (a : L) (i : Fin n) : S.starMeans p a i = S.row a (siteBelief p i) := by
  rw [row_predict]
  exact p.expect_congr fun _ => S.model.symmetric _ _

include s in
theorem proxy_variation (a : L) :
    variation (S.starProxy p H t a) (S.starProxy q H t a) ≤ 2*t*S.r*qreal L*sitesGap p q := by
  rw [starProxy,starProxy,variation_bind]
  apply (compare_coin_vector (fun i => Set.Ioo_subset_Icc_self (S.mean_valid s p a i))
    (fun i => Set.Ioo_subset_Icc_self (S.mean_valid s q a i))).trans
  have ht := s.pos
  have hh := S.hr.1
  have he (i : Fin n) : |t/n*S.starMeans p a i-t/n*S.starMeans q a i| ≤
      t/n*(S.r*qreal L)*msgGap (siteBelief p i) (siteBelief q i) := by
    have hv (u v : Msg L) : S.row a u-S.row a v =
        S.r*qreal L*(u.val a-v.val a) := by unfold row; ring
    rw [← mul_sub,mean_row,mean_row,hv,← mul_assoc,abs_mul,abs_of_pos (mul_pos ht
      (mul_pos hh (qpos L)))]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun b => |(siteBelief p i).val b-(siteBelief q i).val b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)) (mul_pos ht (mul_pos hh (qpos L))).le
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => he i)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← Finset.mul_sum,sitesGap,expect_uniform,Fintype.card_fin]
  ring

def rootValue (t : ℝ) (f : Msg L → ℝ) (p : FiniteLaw (Labels n L)) :=
  (uniform L).readPay (S.starProxy p H t) f

def proxyLip (t : ℝ) := 6*t*S.r*qreal L

omit [DecidableEq L] in
include s in
theorem proxyLip_pos : 0 < S.proxyLip t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht := (div_pos_iff_of_pos_right hn).mp s.pos
  exact mul_pos (mul_pos (mul_pos (by norm_num) ht) S.hr.1) (qpos L)

include s in
theorem rootValue_lip {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    SiteLip (S.rootValue (n := n) H t f) (((k:ℝ)+1)*S.proxyLip t) := by
  intro p q
  apply (read_lip hf _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (((uniform L).expect_mono (S.proxy_variation s H p q)).trans_eq
    (expect_const _ _)) (by positivity : 0 ≤ 3*((k:ℝ)+1))).trans_eq
  unfold proxyLip; ring

omit [NeZero n] in
theorem rootValue_bound (t : ℝ) {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    |S.rootValue H t f p| ≤ 1 := abs_expect_le _ fun _ => hf.bound _

end Sym
end Astra

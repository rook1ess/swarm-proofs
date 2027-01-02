module
public import Visibility.Thinning
public import Astra.ProductChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary Function

variable {L : Type*} {n : ℕ}

def Changes (F : Sample n L → ℝ) (d : ℝ) :=
  (∀ x, Osc (fun g => F (x,g)) (fun _ => d)) ∧
  (∀ g, Osc (fun x => F (x,g)) (fun _ => d))

namespace SBM
variable [Fintype L] (M : SBM L) {t b d : ℝ} {F : Sample n L → ℝ}

theorem small_eventually (ht : 0 < t) (hb : 1 ≤ b) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ Binary.Small (t/n) b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*t*b)),
      eventually_gt_atTop (0:ℕ)] with n hn hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  refine ⟨hn',div_pos ht hn',hb,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  linarith

theorem label_change (hn : 0 < (n : ℝ)) (s : Binary.Small (t/n) b)
    (hu : ∀ a c, M.kernel a c ≤ b) (hd : 0 ≤ d) (hf : Changes F d) :
    Osc (fun x => (M.channel t x).expect fun g => F (x,g)) (fun _ => t*b*d + d) := by
  have hw : Binary.Bounded (M.weights n) b := fun x _ => ⟨M.positive _ _,hu _ _⟩
  have hv (y : Labels n L) (e : Edge n) :=
    Set.Ioo_subset_Icc_self (valid s hw y e)
  intro x i a c
  let u := update x i a
  let v := update x i c
  apply (abs_sub_le _ ((M.channel t v).expect fun g => F (u,g)) _).trans
  apply add_le_add
  · rw [Model.channel_eq]
    apply (compare_products (hv u) (hv v) (hf.1 u)).trans
    simp only [← mul_sub,abs_mul,abs_of_pos s.pos,← Finset.mul_sum,← Finset.sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_star M.toModel hw s.hpos x i a c) s.pos.le) hd)
    exact le_of_eq (by field_simp)
  · rw [← expect_sub]
    exact abs_expect_le _ fun g => hf.2 g x i a c

theorem joint_variance (hn : 0 < (n : ℝ)) (s : Binary.Small (t/n) b)
    (hu : ∀ a c, M.kernel a c ≤ b) (hd : 0 ≤ d) (hf : Changes F d) :
    (M.joint n t).covariance F F ≤ (n : ℝ) * (t*b*d^2 + (t*b*d+d)^2) := by
  classical
  have : Nonempty L := M.inhabited
  rw [Model.joint,variance_bind,mul_add]
  apply add_le_add
  · apply le_trans _ ((M.iid n).expect_const _).le
    apply expect_mono
    intro x
    rw [Model.channel_eq]
    apply (trial_variance s (fun _ => ⟨M.positive _ _,hu _ _⟩) (hf.1 x)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (edge_count n)
      (mul_nonneg (mul_nonneg s.pos.le s.hpos.le) (sq_nonneg d)))
    exact le_of_eq (by field_simp)
  · have h := variance_coarse (fun _ => M.prior) (M.label_change hn s hu hd hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h

theorem variance_linear (ht : 0 < t) (hd : 0 ≤ d) (F : ∀ n, Sample n L → ℝ)
    (hf : ∀ n, Changes (F n) d) :
    ∃ K : ℝ, ∀ᶠ n in atTop, (M.joint n t).covariance (F n) (F n) ≤ (n : ℝ)*K := by
  obtain ⟨r,_,hr⟩ := M.bound
  let b := max 1 r
  refine ⟨t*b*d^2 + (t*b*d+d)^2,?_⟩
  filter_upwards [small_eventually ht (le_max_left 1 r)] with n hn
  exact M.joint_variance hn.1 hn.2 (fun a c => (hr a c).trans (le_max_right _ _)) hd (hf n)

end SBM

theorem bad_signed {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (F : Ω → ℝ)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (hm : 2*ε ≤ |P.expect F/u|) :
    prob P (fun x => ¬ ε < |F x/u|) ≤ P.covariance F F / (ε*u)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (ε*u)^2),prob,← expect_mul_right,covariance_centered]
  apply expect_mono
  intro x
  unfold hit
  split
  · rename_i h
    rw [one_mul,← sq,← sq_abs (F x - P.expect F)]
    apply pow_le_pow_left₀ (mul_pos hε hu).le
    rw [abs_div,abs_of_pos hu,le_div_iff₀ hu] at hm
    have hx := not_lt.mp h
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu] at hx
    have he := abs_sub_le (P.expect F) (F x) 0
    rw [sub_zero,sub_zero,abs_sub_comm (P.expect F)] at he
    linarith
  · rw [zero_mul]
    exact mul_self_nonneg _

namespace SBM
variable [Fintype L] (M : SBM L) {t d r : ℝ}

theorem high_of_signed (ht : 0 < t) {f : L → ℝ} (x : Algorithm)
    (hd : 0 ≤ d) (hosc : ∀ n, Changes (signedSum f (x n)) d)
    (hlim : Tendsto (fun n => (M.joint n t).expect (signedSum f (x n)) / (n : ℝ))
      atTop (𝓝 r)) (hr : r ≠ 0) : M.High t f := by
  let ε := |r| / 3
  have hp : 0 < ε := by unfold ε; positivity
  have he : 2*ε < |r| := by unfold ε; linarith [abs_pos.mpr hr]
  obtain ⟨K,hK⟩ := M.variance_linear ht hd _ hosc
  refine ⟨ε,hp,x,?_⟩
  have h0 := tendsto_natCast_atTop_atTop.const_div_atTop (K / ε^2)
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le _ _)
  filter_upwards [hK,hlim.abs.eventually_const_lt he,eventually_gt_atTop (0:ℕ)] with n hk hm hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := bad_signed _ _ hn' hp hm.le
  rw [prob_compl] at h
  rw [sub_le_comm]
  apply h.trans
  apply (div_le_div_of_nonneg_right hk (sq_nonneg _)).trans_eq
  field_simp

end SBM
end Visibility

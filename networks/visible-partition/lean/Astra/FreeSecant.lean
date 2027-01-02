module

public import Astra.FreeField

@[expose] public section
noncomputable section
namespace Astra
open Supply MeasureTheory

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L]

namespace Sym
variable (S : Sym L) {t u a M : ℝ} {A B : Supply L}

omit [DecidableEq L] in
theorem coupling_cap (μ ν : Law L) : S.coupling μ ν ≤ S.markBound := by
  refine (integral_mono (compact_int (S.probe_cont ν))
    (integrable_const S.markBound) (S.probe_cap ν)).trans_eq ?_
  simp

omit [DecidableEq L] in
theorem H_bounds (μ : Law L) : S.Hamiltonian μ ∈ Set.Icc 0 S.markBound :=
  ⟨div_nonneg (S.coupling_nonneg μ μ) (by norm_num), by
    unfold Hamiltonian; linarith [S.coupling_cap μ μ,S.markBound_pos]⟩

omit [DecidableEq L] in
theorem H_inc {x y : Balanced L} (h : Refines x.val y.val) :
    S.Hamiltonian x.val ≤ S.Hamiltonian y.val := by
  have he := S.coupling_inc h x.property
  rw [S.coupling_comm y.val x.val] at he
  exact div_le_div_of_nonneg_right (he.trans (S.coupling_inc h y.property)) (by norm_num)

theorem time_bounds (A : Supply L) (ht : 0 ≤ t) (htu : t ≤ u) :
    Refines (S.star t A).val (S.star u A).val ∧
    (u-t)*S.Hamiltonian (S.star t A).val ≤ S.free u A - S.free t A ∧
    S.free u A - S.free t A ≤ (u-t)*S.Hamiltonian (S.star u A).val := by
  let g := standard A (ht.trans htu)
  have h : Fits (1+u+A.mass) t A := ⟨g.pos,ht,by linarith⟩
  have hi := time_inc h g htu
  rw [S.star_eq h,S.star_eq g,S.free_eq h,S.free_eq g]
  have he := S.field_secant hi
  simp only [id_eq] at he
  unfold Hamiltonian
  exact ⟨S.choice_order hi,by linarith [he.1],by linarith [he.2]⟩

theorem push_bounds (A : Supply L) (ht : 0 ≤ t) (ha : 0 ≤ a) (D : Balanced L) :
    Refines (S.star t A).val (S.star t (A.push ha D)).val ∧
    a*S.coupling (S.star t A).val D.val ≤ S.free t (A.push ha D) - S.free t A ∧
    S.free t (A.push ha D) - S.free t A ≤ a*S.coupling (S.star t (A.push ha D)).val D.val := by
  have h : Fits (1+t+(A.push ha D).mass) t A := by
    rw [push_mass]; exact ⟨by linarith [A.nonneg],ht,by linarith⟩
  let g := standard (A.push ha D) ht
  have hi := push_inc ha h D g
  rw [S.star_eq h,S.star_eq g,S.free_eq h,S.free_eq g]
  exact ⟨S.choice_order hi,by simpa using S.field_secant hi⟩

theorem free_lip (A : Supply L) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |S.free t A - S.free u A| ≤ S.markBound * |t-u| := by
  have h (t u : ℝ) (ht : 0 ≤ t) (h : t ≤ u) :
      |S.free u A - S.free t A| ≤ S.markBound * |u-t| := by
    have he := (S.time_bounds A ht h).2
    rw [abs_of_nonneg ((mul_nonneg (sub_nonneg.mpr h) (S.H_bounds _).1).trans he.1),
      abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
    exact he.2.trans (mul_le_mul_of_nonneg_left (S.H_bounds _).2 (sub_nonneg.mpr h))
  rcases le_total u t with hl|hl
  · exact h u t hu hl
  rw [abs_sub_comm,abs_sub_comm t u]
  exact h t u ht hl

theorem free_cont (A : Supply L) (T : ℝ) :
    ContinuousOn (fun t => S.free t A) (Set.Icc 0 T) := by
  have h : LipschitzOnWith (Real.toNNReal S.markBound) (fun t => S.free t A) (Set.Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ S.markBound_pos.le]
    exact S.free_lip A ht.1 hu.1
  exact h.continuousOn

omit [DecidableEq L] in
theorem ψ_nonneg (ht : 0 ≤ t) {μ : Law L} (hm : Centered μ) : 0 ≤ S.ψ t μ :=
  hasSum_le (fun k => mul_nonneg (pois_nonneg ht k) (S.site_nonneg μ k))
    hasSum_zero (S.site_sum ht hm)

omit [DecidableEq L] in
theorem ψ_upper (ht : 0 ≤ t) {μ : Law L} (hm : Centered μ) :
    S.ψ t μ ≤ t * Real.log S.upper := by
  refine hasSum_le ?_ (S.site_sum ht hm) ((pois_mean t).mul_right (Real.log S.upper))
  intro k
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (S.site_upper hm k) (pois_nonneg ht k)

theorem free_bounds (A : Supply L) (ht : 0 ≤ t) :
    S.free t A ∈ Set.Icc 0 ((1+t+A.mass)*S.markBound) := by
  have hp : 0 ≤ S.free 0 A := by
    rw [free_start]
    exact S.ψ_nonneg (by linarith [A.nonneg]) (input (standard A le_rfl) blank.law).property
  refine ⟨hp.trans (sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr ht)
    (S.H_bounds _).1).trans (S.time_bounds A le_rfl ht).2.1)),?_⟩
  let h := standard A ht
  rw [S.free_eq h,S.value_choice,Engine.potential]
  apply (sub_le_self _ (mul_nonneg (div_nonneg ht (by norm_num)) (S.coupling_nonneg _ _))).trans
  have hu := S.ψ_upper h.pos.le (input h (S.choice h)).property
  exact hu.trans (mul_le_mul_of_nonneg_left (by
    unfold markBound
    nlinarith [S.upper_ge,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le S.upper_ge)]) h.pos.le)

end Sym
end Astra

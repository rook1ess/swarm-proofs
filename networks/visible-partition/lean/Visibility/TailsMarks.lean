module
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Independent marks from two sources, for every statistic of the likelihood
products. When only some numbers of marks of the second source are shown, the
others are replaced by an affine lower bound. -/

set_option linter.unusedSectionVars false

namespace MarkTest
open MeasureTheory Real
variable {L : Type*} [Fintype L] {M : SBM L} (F : MarkTest M) {C b s h : ℝ} {k : ℕ}

/-- The relative entropy of a tree with the given marks at its root. -/
def entropy (M : SBM L) (t : ℝ) : MarkTest M where
  F _ v := Λ (M.mass t v)
  cont _ := M.lambda_mass_cont t
  dep := by
    intro k j v w he
    have hm : M.mass t v = M.mass t w :=
      Finset.sum_congr rfl fun a _ => by rw [SBM.star,SBM.star,he]
    rw [hm]

/-- The statistic grows at most geometrically in the number of marks. -/
def Tame (C b : ℝ) : Prop := ∀ k (v : Children L k), |F.F k v| ≤ C*b^k

theorem site_tame (M : SBM L) {t b : ℝ} (ht : 0 ≤ t) (hb : ∀ a c, M.kernel a c ≤ b)
    (f : C(Msg L,ℝ)) : (site M t f).Tame (exp t*‖f‖) b := fun k v =>
  (M.test_envelope ht hb f v).trans_eq (by ring)

theorem entropy_tame (M : SBM L) {t b : ℝ} (ht : 0 ≤ t) (hb : ∀ a c, M.kernel a c ≤ b) :
    (entropy M t).Tame (exp t^2+1) (max (b^2) 1) := by
  intro k v
  apply (M.lambda_upper hb ht v).trans
  have h₁ : (b^2)^k ≤ max (b^2) 1^k := pow_le_pow_left₀ (sq_nonneg b) (le_max_left _ _) k
  have h₂ : 1 ≤ max (b^2) 1^k := one_le_pow₀ (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (exp t))
  linarith

/-- The mean over `j` further marks with message law `y`, with its Poisson weight. -/
def after (y : Law L) (h : ℝ) (j : ℕ) (v : Children L k) : ℝ :=
  pois h j*∫ w, F.F (k+j) (Fin.append v w) ∂draws y j

theorem after_cont (y : Law L) (h : ℝ) (j : ℕ) : Continuous (F.after (k := k) y h j) :=
  continuous_const.mul (F.two_cont y k j)

variable {F}

theorem Tame.after (hF : F.Tame C b) (y : Law L) (hh : 0 ≤ h) (j : ℕ) (v : Children L k) :
    ‖F.after y h j v‖ ≤ pois h j*b^j*(C*b^k) := by
  have h₁ := norm_integral_le_of_norm_le_const (μ := draws y j)
    (f := fun w => F.F (k+j) (Fin.append v w)) (Eventually.of_forall fun w => hF _ _)
  rw [probReal_univ,mul_one] at h₁
  rw [MarkTest.after,norm_mul,Real.norm_of_nonneg (pois_nonneg hh j)]
  apply (mul_le_mul_of_nonneg_left h₁ (pois_nonneg hh j)).trans_eq
  rw [pow_add]
  ring

theorem Tame.after_summable (hF : F.Tame C b) (y : Law L) (hh : 0 ≤ h) (v : Children L k) :
    Summable fun j => F.after y h j v :=
  Summable.of_norm_bounded ((pois_geom h b).mul_right _) fun j => hF.after y hh j v

theorem Tame.two (hF : F.Tame C b) (x y : Law L) (k j : ℕ) :
    ‖F.two x y k j‖ ≤ C*b^(k+j) := by
  have h₁ (v : Children L k) := norm_integral_le_of_norm_le_const (μ := draws y j)
    (f := fun w => F.F (k+j) (Fin.append v w)) (Eventually.of_forall fun w => hF _ _)
  simp only [probReal_univ,mul_one] at h₁
  have h₂ := norm_integral_le_of_norm_le_const (μ := draws x k)
    (f := fun v => ∫ w, F.F (k+j) (Fin.append v w) ∂draws y j) (Eventually.of_forall h₁)
  rwa [probReal_univ,mul_one] at h₂

theorem Tame.one (hF : F.Tame C b) (x : Law L) (n : ℕ) : ‖F.one x n‖ ≤ C*b^n := by
  have h₁ := norm_integral_le_of_norm_le_const (μ := draws x n)
    (f := F.F n) (Eventually.of_forall fun v => hF n v)
  rwa [probReal_univ,mul_one] at h₁

/-- Poisson marks from two sources are Poisson marks from the mixture. -/
theorem Tame.merge (hF : F.Tame C b) (x y : M.Domain) (r : Portion) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hr : (s+h)*r.val = s) :
    HasSum (fun k => pois s k*∑' j, pois h j*F.two x.val y.val k j)
      (∑' n, pois (s+h) n*F.one (M.blend r y x).val n) := by
  let u := fun ij : ℕ × ℕ => pois s ij.1*(pois h ij.2*F.two x.val y.val ij.1 ij.2)
  have hu : Summable u := by
    have major := summable_mul_of_summable_norm (pois_geom s b).norm
      ((pois_geom h b).mul_right C).norm
    refine Summable.of_norm_bounded major ?_
    rintro ⟨k,j⟩
    simp only [u,norm_mul,Real.norm_of_nonneg (pois_nonneg hs _),
      Real.norm_of_nonneg (pois_nonneg hh _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF.two x.val y.val k j)
      (pois_nonneg hh j)) (pois_nonneg hs k)).trans_eq
    rw [pow_add]
    ring
  have hv : ∑' p, u p = ∑' n, pois (s+h) n*F.one (M.blend r y x).val n := by
    let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    rw [← e.tsum_eq u]
    refine (e.summable_iff.mpr hu).tsum_sigma.trans ?_
    apply tsum_congr
    intro n
    rw [F.split_pois x y r s h hr,MarkTest.diagTerm,← Finset.sum_finset_coe,tsum_fintype]
    rfl
  rw [← hv,hu.tsum_prod]
  simpa only [u,tsum_mul_left] using hu.prod.hasSum

/-- A pointwise bound by the mean over the second source, summed over the first. -/
theorem Tame.merge_le (hF : F.Tame C b) (x y : M.Domain) (r : Portion) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hr : (s+h)*r.val = s) {g : ∀ k, Children L k → ℝ}
    (hg : ∀ k, Continuous (g k)) (hle : ∀ k v, g k v ≤ ∑' j, F.after y.val h j v) {A : ℝ}
    (hA : HasSum (fun k => pois s k*∫ v, g k v ∂draws x.val k) A) :
    A ≤ ∑' n, pois (s+h) n*F.one (M.blend r y x).val n := by
  refine hasSum_le (fun k => mul_le_mul_of_nonneg_left ?_ (pois_nonneg hs k)) hA
    (hF.merge x y r hs hh hr)
  have hc := fun j => F.after_cont (k := k) y.val h j
  have hy := fun j (v : Children L k) => hF.after y.val hh j v
  have hm := (pois_geom h b).mul_right (C*b^k)
  apply (integral_mono (compact_int (hg k)) (compact_int (continuous_tsum hc hm hy))
    (hle k)).trans_eq
  rw [integral_series hc hm hy]
  apply tsum_congr
  intro j
  unfold MarkTest.after
  rw [integral_const_mul]
  rfl

/-- If the marks of the second source are only shown when their number lies in
`K`, an affine lower bound of the statistic takes the place of the others. -/
theorem Tame.reserve (hF : F.Tame C b) {y : Law L} (hy : M.HasPrior y) (hh : 0 ≤ h)
    (v : Children L k) (K : Finset ℕ) (α : ℝ) (c : L → ℝ)
    (hmin : ∀ j (u : Children L j),
      α+∑ a, c a*M.star (s+h) a (Fin.append v u) ≤ F.F (k+j) (Fin.append v u)) :
    ∑ j ∈ K, F.after y h j v+α*(1-∑ j ∈ K, pois h j)+
      ∑ a, c a*(M.star s a v*(1-∑ j ∈ K, pois (h*M.degree a) j)) ≤ ∑' j, F.after y h j v := by
  have hstar (j : ℕ) (a : L) : pois h j*∫ u, M.star (s+h) a (Fin.append v u) ∂draws y j =
      M.star s a v*pois (h*M.degree a) j := by
    have e : ∫ u : Children L j, M.star (s+h) a (Fin.append v u) ∂draws y j =
        M.star s a v*exp (-h*(M.degree a-1))*M.degree a^j := by
      simp only [M.star_append]
      rw [integral_const_mul,draws,
        integral_fintype_prod_eq_pow (M.field a),Fintype.card_fin,M.field_mean hy]
    rw [e,pois,pois,mul_pow,show -(h*M.degree a) = -h+-h*(M.degree a-1) by ring,exp_add]
    ring
  let T := fun j => F.after y h j v-(α*pois h j+
    ∑ a, c a*(M.star s a v*pois (h*M.degree a) j))
  have hT (j : ℕ) : 0 ≤ T j := by
    have hc (a : L) : Continuous fun u : Children L j => M.star (s+h) a (Fin.append v u) :=
      (M.star_cont _ a).comp (append_cont.comp (continuous_const.prodMk continuous_id))
    have hF' : Continuous fun u : Children L j => F.F (k+j) (Fin.append v u) :=
      (F.cont _).comp (append_cont.comp (continuous_const.prodMk continuous_id))
    have hi : Integrable (fun u : Children L j =>
        ∑ a, c a*M.star (s+h) a (Fin.append v u)) (draws y j) :=
      compact_int (continuous_finsetSum _ fun a _ => continuous_const.mul (hc a))
    have h₁ := integral_mono (μ := draws y j) ((integrable_const α).add hi) (compact_int hF')
      (fun u => hmin j u)
    have e₁ : ∫ u : Children L j, (α+∑ a, c a*M.star (s+h) a (Fin.append v u)) ∂draws y j =
        α+∑ a, c a*∫ u, M.star (s+h) a (Fin.append v u) ∂draws y j := by
      rw [integral_add (integrable_const α) hi,integral_finsetSum _ fun a _ =>
        (compact_int (hc a)).const_mul _]
      simp only [integral_const,probReal_univ,one_smul,integral_const_mul]
    have h₂ := mul_le_mul_of_nonneg_left (e₁.symm.trans_le h₁) (pois_nonneg hh j)
    have e₂ : pois h j*(α+∑ a, c a*∫ u, M.star (s+h) a (Fin.append v u) ∂draws y j) =
        α*pois h j+∑ a, c a*(M.star s a v*pois (h*M.degree a) j) := by
      rw [mul_add,Finset.mul_sum,mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,hstar]
    rw [e₂] at h₂
    exact sub_nonneg.mpr h₂
  have hsum : HasSum T (∑' j, F.after y h j v-(α*1+∑ a, c a*(M.star s a v*1))) :=
    (hF.after_summable y hh v).hasSum.sub (((pois_total h).mul_left α).add
      (hasSum_sum fun a _ => ((pois_total (h*M.degree a)).mul_left (M.star s a v)).mul_left (c a)))
  have h₃ := sum_le_hasSum K (fun j _ => hT j) hsum
  have h₄ : ∑ j ∈ K, T j = ∑ j ∈ K, F.after y h j v-(α*∑ j ∈ K, pois h j+
      ∑ a, c a*(M.star s a v*∑ j ∈ K, pois (h*M.degree a) j)) := by
    unfold T
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
    congr 2
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum,← Finset.mul_sum]
  rw [h₄] at h₃
  have h₅ : ∑ a, c a*(M.star s a v*(1-∑ j ∈ K, pois (h*M.degree a) j)) =
      ∑ a, c a*(M.star s a v*1)-∑ a, c a*(M.star s a v*∑ j ∈ K, pois (h*M.degree a) j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h₅]
  linarith

end MarkTest
end Visibility

module
public import Visibility.RateCover
public import Visibility.GroupsPairs

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The hidden part of the predicted edges is bounded by the covariances of hidden
parts with labels and by the hidden size of the one point posteriors.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {d b ρ : ℝ} {n : ℕ}

/-- The hidden part of the kernel. -/
def offClass (M : SBM L) (π : Grouping L C) (a c : L) : ℝ := M.difference (M.flatten π) a c

omit [DecidableEq L] [Nonempty L] in
theorem offClass_symm (a c : L) : offClass M π a c = offClass M π c a := by
  unfold offClass SBM.difference
  rw [M.symmetric a c,(M.flatten π).symmetric a c]

omit [DecidableEq L] [Nonempty L] in
theorem offClass_abs (hM : Margins M d b ρ) (a c : L) : |offClass M π a c| ≤ b := by
  have h₁ := hM.kernel a c
  have h₂ : (M.quotient π).kernel (π.val a) (π.val c) ≤ b :=
    M.quotient_bound π (fun i l => (hM.kernel i l).2) _ _
  have h₃ := (M.quotient π).positive (π.val a) (π.val c)
  have h₀ := hM.low
  change |M.kernel a c-(M.quotient π).kernel (π.val a) (π.val c)| ≤ b
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃,h₀]

omit [DecidableEq L] [Nonempty L] in
theorem offClass_part (he : M.Equitable π) (c : C) (j : L) :
    ∑ a, M.part π c a*offClass M π a j = 0 := by
  have h₁ : ∑ a, M.part π c a*M.kernel a j =
      (M.quotient π).kernel (π.val j) c*(M.coarsePrior π).weight c := by
    rw [← (M.equitable_iff π).mp he j c]
    exact Finset.sum_congr rfl fun a _ => by rw [M.symmetric a j]
  have h₂ : ∑ a, M.part π c a*(M.flatten π).kernel a j =
      (M.coarsePrior π).weight c*(M.quotient π).kernel c (π.val j) := by
    change _ = (∑ a, M.part π c a)*_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : π.val a = c
    · subst ha
      rfl
    · simp [part,ha]
  unfold offClass SBM.difference
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [h₁,h₂,(M.quotient π).symmetric c (π.val j)]
  ring

omit [Nonempty L] in
theorem offClass_expand (he : M.Equitable π) (l j : L) :
    offClass M π l j = ∑ a, offClass M π a j*hideTest M π a l := by
  have h₀ := offClass_part he (π.val l) j
  have h₁ : ∑ a, offClass M π a j*(if l = a then (1:ℝ) else 0) = offClass M π l j := by simp
  have h₂ : ∑ a, offClass M π a j*(M.prior.weight a/(M.coarsePrior π).weight (π.val a)*
      (if π.val l = π.val a then 1 else 0)) = 0 := by
    have h₃ : ∑ a, offClass M π a j*(M.prior.weight a/(M.coarsePrior π).weight (π.val a)*
        (if π.val l = π.val a then 1 else 0)) =
        (∑ a, M.part π (π.val l) a*offClass M π a j)/(M.coarsePrior π).weight (π.val l) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : π.val a = π.val l
      · simp only [part,ha,ite_true]
        ring
      · simp [part,ha,Ne.symm ha]
    rw [h₃,h₀,zero_div]
  unfold hideTest
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [h₁,h₂,sub_zero]

omit [Nonempty L] in
theorem rough_sum (P : FiniteLaw (Labels n L)) (i : Fin n) :
    ∑ a, |P.expect (hiddenFn M π (i,a))| = rough M π (SBM.vertex i P) := by
  rw [← hide_rough]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hide_linear]
  congr 1
  exact (msg_sum P (labelsAt n i) (hideTest M π a)).symm

omit [Nonempty L] in
/-- The posterior mean of the hidden part of the kernel against one label. -/
theorem offClass_mean (hM : Margins M d b ρ) (he : M.Equitable π) (P : FiniteLaw (Labels n L))
    (j : Fin n) (a : L) :
    |P.expect fun x => offClass M π a (x j)| ≤ b*rough M π (SBM.vertex j P) := by
  have hb : 0 ≤ b := zero_le_one.trans hM.high
  have h₁ : (P.expect fun x => offClass M π a (x j)) =
      ∑ c, offClass M π c a*P.expect (hiddenFn M π (j,c)) := by
    simp only [← expect_mul_left,← expect_fintype_sum]
    refine expect_congr _ fun x => ?_
    rw [offClass_symm]
    exact offClass_expand he (x j) a
  rw [h₁,← rough_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (offClass_abs hM c a) (abs_nonneg _)

/-- The covariances for one ordered pair of vertices. -/
def pairCovs (M : SBM L) (π : Grouping L C) (P : FiniteLaw (Labels n L)) (i j : Fin n) : ℝ :=
  ∑ a, ∑ c, P.covariance (hiddenFn M π (i,a)) (indic (labelsAt n j) c)^2

omit [Nonempty L] in
theorem pairCovs_nonneg (P : FiniteLaw (Labels n L)) (i j : Fin n) : 0 ≤ pairCovs M π P i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty L] in
theorem pairCovs_sum (P : FiniteLaw (Labels n L)) :
    ∑ i, ∑ j, pairCovs M π P i j = labelCovs M π P := by
  unfold labelCovs spreadsOf spreadOf pairCovs
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]

omit [Nonempty L] in
theorem offClass_edge (hM : Margins M d b ρ) (he : M.Equitable π) (P : FiniteLaw (Labels n L))
    (i j : Fin n) : (P.expect fun x => offClass M π (x i) (x j))^2 ≤
      2*b^2*Fintype.card L^2*pairCovs M π P i j+
        2*b^2*(rough M π (SBM.vertex i P)^2*rough M π (SBM.vertex j P)^2) := by
  have hb : 0 ≤ b := zero_le_one.trans hM.high
  let e := fun c : L => indic (labelsAt n j) c
  let S := ∑ a, ∑ c, offClass M π a c*P.covariance (hiddenFn M π (i,a)) (e c)
  let R := ∑ a, P.expect (hiddenFn M π (i,a))*P.expect fun x => offClass M π a (x j)
  have h₁ : (P.expect fun x => offClass M π (x i) (x j)) = S+R := by
    have h₂ (x : Labels n L) : offClass M π (x i) (x j) =
        ∑ a, ∑ c, offClass M π a c*(hiddenFn M π (i,a) x*e c x) := by
      rw [offClass_expand he]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h₃ : ∑ c, offClass M π a c*(hiddenFn M π (i,a) x*e c x) =
          ∑ c, if x j = c then offClass M π a c*hideTest M π a (x i) else 0 :=
        Finset.sum_congr rfl fun c _ => by
          by_cases h : x j = c <;> simp [e,indic,labelsAt,h,hiddenFn]
      rw [h₃,Finset.sum_ite_eq]
      simp
    have h₄ (a : L) : (P.expect fun x => offClass M π a (x j)) =
        ∑ c, offClass M π a c*P.expect (e c) := by
      simp only [← expect_mul_left,← expect_fintype_sum]
      refine expect_congr _ fun x => ?_
      rw [Finset.sum_eq_single (x j)]
      · simp [e,indic,labelsAt]
      · intro c _ hc
        simp [e,indic,labelsAt,Ne.symm hc]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [h₂,expect_fintype_sum,expect_mul_left]
    unfold S R
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h₄,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold covariance
    ring
  have h₂ : S^2 ≤ b^2*Fintype.card L^2*pairCovs M π P i j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (L × L))
      (fun z => offClass M π z.1 z.2) (fun z => P.covariance (hiddenFn M π (i,z.1)) (e z.2))
    simp only [Fintype.sum_prod_type] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (pairCovs_nonneg P i j)
    have h₃ (a c : L) : offClass M π a c^2 ≤ b^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (offClass_abs hM a c) 2
    apply (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => h₃ a c).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have h₃ : |R| ≤ b*(rough M π (SBM.vertex i P)*rough M π (SBM.vertex j P)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h₄ (a : L) : |P.expect (hiddenFn M π (i,a))*P.expect fun x => offClass M π a (x j)| ≤
        |P.expect (hiddenFn M π (i,a))| * (b*rough M π (SBM.vertex j P)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (offClass_mean hM he P j a) (abs_nonneg _)
    apply (Finset.sum_le_sum fun a _ => h₄ a).trans_eq
    rw [← Finset.sum_mul,rough_sum]
    ring
  have h₄ : R^2 ≤ b^2*(rough M π (SBM.vertex i P)^2*rough M π (SBM.vertex j P)^2) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h₃ 2).trans_eq (by ring)
  rw [h₁]
  have h₅ : (S+R)^2 ≤ 2*S^2+2*R^2 := by nlinarith only [sq_nonneg (S-R)]
  linarith only [h₂,h₄,h₅]

theorem edges_le (f : Fin n → Fin n → ℝ) (h : ∀ i j, 0 ≤ f i j) :
    ∑ e : Edge n, f e.val.1 e.val.2 ≤ ∑ i, ∑ j, f i j := by
  have h₁ : ∑ e : Edge n, f e.val.1 e.val.2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2), f z.1 z.2 :=
    (Finset.sum_subtype (p := fun z : Fin n × Fin n => z.1 < z.2)
      (Finset.univ.filter fun z : Fin n × Fin n => z.1 < z.2) (by simp) fun z => f z.1 z.2).symm
  rw [h₁,← Fintype.sum_prod_type (f := fun z : Fin n × Fin n => f z.1 z.2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => h _ _

omit [Nonempty L] in
theorem inner_sum [NeZero n] (P : FiniteLaw (Labels n L)) :
    n*inner₂ M π (emp P) = ∑ i : Fin n, rough M π (SBM.vertex i P)^2 := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold inner₂
  rw [emp_mean P (f := fun u => rough M π u^2) ((rough_cont M π).pow 2),expect_uniform,
    Fintype.card_fin]
  field_simp

/-- The hidden part of the predicted edges. -/
theorem edges_cover [NeZero n] (hM : Margins M d b ρ) (he : M.Equitable π)
    (P : FiniteLaw (Labels n L)) : Split.hiddenPart M π P ≤
      2*b^2*Fintype.card L^2*(labelCovs M π P/n)+8*b^2*(n*inner₂ M π (emp P)) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let r := fun i => rough M π (SBM.vertex i P)^2
  let f := fun i j => 2*b^2*Fintype.card L^2*pairCovs M π P i j+2*b^2*(r i*r j)
  have h₀ (i j) : 0 ≤ f i j := by
    have := pairCovs_nonneg (M := M) (π := π) P i j
    have h₁ : 0 ≤ r i := sq_nonneg _
    have h₂ : 0 ≤ r j := sq_nonneg _
    positivity
  have h₁ : ∑ e : Edge n, (P.expect fun l => M.difference (M.flatten π) (l e.val.1) (l e.val.2))^2 ≤
      ∑ i, ∑ j, f i j :=
    (Finset.sum_le_sum fun e _ => offClass_edge hM he P e.val.1 e.val.2).trans (edges_le f h₀)
  have h₂ : ∑ i, ∑ j, f i j =
      2*b^2*Fintype.card L^2*labelCovs M π P+2*b^2*(n*inner₂ M π (emp P))^2 := by
    unfold f
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    rw [pairCovs_sum,inner_sum,← Finset.sum_mul,← pow_two (∑ i, r i)]
  have h₃ : (n*inner₂ M π (emp P))^2 ≤ 4*n*(n*inner₂ M π (emp P)) := by
    have h₄ := inner₂_nonneg M π (emp P)
    have h₅ := inner₂_le (M := M) (π := π) (emp P)
    have h₆ : 0 ≤ n*inner₂ M π (emp P) := by positivity
    have h₇ : n*inner₂ M π (emp P) ≤ 4*n := by nlinarith
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₇ h₆
  unfold Split.hiddenPart
  rw [h₂] at h₁
  have h₄ : 1/(n:ℝ)*(2*b^2*Fintype.card L^2*labelCovs M π P+
      2*b^2*(4*n*(n*inner₂ M π (emp P)))) =
      2*b^2*Fintype.card L^2*(labelCovs M π P/n)+8*b^2*(n*inner₂ M π (emp P)) := by
    field_simp
    ring
  rw [← h₄]
  refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
  have h₅ : 0 ≤ 2*b^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₃ h₅]

omit [DecidableEq L] [Nonempty L] in
/-- The hidden part of the predicted edges grows with the data. -/
theorem edges_grow {Y : Type*} [Fintype Y] (K : Labels n L → FiniteLaw Y)
    (P : FiniteLaw (Labels n L)) :
    Split.hiddenPart M π P ≤ condition K (Split.hiddenPart M π) P := by
  let F := fun (e : Edge n) (l : Labels n L) =>
    M.difference (M.flatten π) (l e.val.1) (l e.val.2)
  have he : (Split.hiddenPart M π : Eval (Labels n L)) = fun Q => 1/(n:ℝ)*energyOf F Q := rfl
  have h₁ : condition K (fun Q => 1/(n:ℝ)*energyOf F Q) P =
      1/(n:ℝ)*condition K (energyOf F) P := expect_mul_left _ _ _
  rw [he,h₁]
  exact mul_le_mul_of_nonneg_left (energy_grows K F P) (by positivity)

end Inside
end Visibility

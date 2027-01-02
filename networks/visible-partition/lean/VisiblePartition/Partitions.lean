module
public import VisiblePartition.Bridge

/-!
# The limit `F` and the two partitions

The limit `F` of the statement is the variational value of the proof, uniformly with an error
`O(n^(-1/2))`. The partitions `V_{t-}` and `V_t` of the statement, defined as joins of equitable
partitions, are the partitions `leftRel` and `nowRel` of the proof, which are read off from fixed
points of belief propagation.
-/

@[expose] public section
noncomputable section
namespace VisiblePartition
open Finset Filter Topology
open scoped Classical
open Astra (FiniteLaw)
open Visibility (SBM Grouping)

universe u

/-! ### The limit -/

section limit
variable {L : Type u} [Fintype L] (N : SBM L)

theorem compact_error {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc a b, |N.entropy n s - N.F s| ≤ C / √n := by
  refine isCompact_Icc.induction_on
    (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ S, |N.entropy n s - N.F s| ≤ C / √n)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨C, hC, h⟩
    exact ⟨C, hC, h.mono fun n hn s hs => hn s (hST hs)⟩
  · rintro S T ⟨C, hC, h⟩ ⟨D, hD, h'⟩
    refine ⟨max C D, le_max_of_le_left hC, ?_⟩
    filter_upwards [h, h'] with n hn hn' s hs
    rcases hs with hs | hs
    · exact (hn s hs).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · exact (hn' s hs).trans (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · intro t ht
    obtain ⟨C, δ, hC, hδ, h⟩ := N.root_error (ha.trans_le ht.1)
    refine ⟨Metric.closedBall t δ, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hδ),
      C, hC.le, h.mono fun n hn s hs => hn s ?_⟩
    rwa [Metric.mem_closedBall, Real.dist_eq] at hs

/-- The limit function increases at most linearly on a compact set. -/
theorem F_step {a b s t : ℝ} (ha : 0 < a) (hat : a ≤ t) (hts : t ≤ s) (hsb : s ≤ b) :
    0 ≤ N.F s - N.F t ∧ N.F s - N.F t ≤ (s - t) * (N.F (b + 1) - N.F a) := by
  have ht := ha.trans_le hat
  have hs := ht.trans_le hts
  refine ⟨sub_nonneg.mpr (N.F_mono ht hts), ?_⟩
  obtain ⟨ν, hν⟩ := N.attained hs.le
  have h₁ := N.tangent_F ht hs hν
  have h₂ := N.tangent_F (hs.trans_le (hsb.trans (by linarith : b ≤ b + 1))) hs hν
  have h₃ := N.F_mono ha (hat.trans hts)
  have h₄ : 0 ≤ N.H ν := div_nonneg (MeasureTheory.integral_nonneg fun v =>
    MeasureTheory.integral_nonneg fun w => Astra.Λ_nonneg (N.link_pos v w)) (by norm_num)
  have h₅ : N.H ν ≤ N.F (b + 1) - N.F a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hts)]

end limit

namespace Model
variable {L : Type u} [Fintype L] (M : Model L) {t : ℝ}

/-- The error bound of `entropy_rate`, with the variational value in place of the limit. -/
theorem uniform_error {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b, |M.entropy n t - M.sbm.F t| ≤ C / √n := by
  obtain ⟨C, _, h⟩ := compact_error M.sbm (b := b + 1) ha
  let K := M.sbm.F (b + 1 + 1) - M.sbm.F a
  refine ⟨C + 2 * b * K, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (b + 1))] with n hn h₂ h₃ t ht
  have h₁ := size_pos h₂
  have ht₀ := ha.trans_le ht.1
  have hb : 0 < b := ht₀.trans_le ht.2
  have hs := shift_ge h₂ ht₀.le
  have hs' : shift n t ≤ b + 1 := by
    have h := shift_sub h₂ t
    have h' : t / ((n : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [ht.2])
    linarith [ht.2]
  have hF := F_step M.sbm ha ht.1 hs hs'
  have hK : 0 ≤ K := sub_nonneg.mpr (M.sbm.F_mono ha (by linarith [ht.1, ht.2]))
  have h₄ : M.sbm.F (shift n t) - M.sbm.F t ≤ 2 * b * K / √n := by
    refine hF.2.trans ?_
    have h := (shift_step h₂ ht₀.le).trans (div_le_div_of_nonneg_right
      (by linarith [ht.2] : 2 * t ≤ 2 * b) (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_right h hK).trans_eq (by ring)
  have h₅ := hn _ ⟨ht.1.trans hs, hs'⟩
  rw [M.entropy_eq h₂ ht₀ (by linarith [ht.2]), add_div]
  calc |M.sbm.entropy n (shift n t) - M.sbm.F t|
      = |(M.sbm.entropy n (shift n t) - M.sbm.F (shift n t)) +
          (M.sbm.F (shift n t) - M.sbm.F t)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h₅ (by rw [abs_of_nonneg hF.1]; exact h₄)

theorem tendsto_entropy (ht : 0 < t) :
    Tendsto (fun n => M.entropy n t) atTop (𝓝 (M.sbm.F t)) := by
  obtain ⟨C, h⟩ := M.uniform_error (b := t) ht
  have h₀ : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (h.mono fun n hn => hn t ⟨le_rfl, le_rfl⟩) h₀

theorem F_eq (ht : 0 < t) : M.F t = M.sbm.F t := (M.tendsto_entropy ht).limUnder_eq

theorem F_eqOn (ht : 0 < t) : Set.EqOn M.F M.sbm.F (Set.Ici t) :=
  fun _ hs => M.F_eq (ht.trans_le hs)

theorem slope_eq (ht : 0 < t) : M.slope t = M.sbm.rightSlope t :=
  derivWithin_congr (M.F_eqOn ht) (M.F_eq ht)

theorem right_slope (ht : 0 < t) : HasDerivWithinAt M.F (M.slope t) (Set.Ici t) t := by
  rw [M.slope_eq ht, M.sbm.slope_formula ht]
  exact (M.sbm.right_derivative ht).congr (M.F_eqOn ht) (M.F_eq ht)

/-! ### Quotients -/

/-- The map from the labels to the classes. -/
def _root_.VisiblePartition.proj (r : Setoid L) : Grouping L (Quotient r) :=
  ⟨Quotient.mk r, Quotient.mk_surjective⟩

omit [Fintype L] in
theorem _root_.VisiblePartition.proj_eq (r : Setoid L) (a b : L) :
    (proj r).val a = (proj r).val b ↔ r a b := Quotient.eq

theorem part_eq (r : Setoid L) (c : Quotient r) (a : L) :
    M.sbm.part (proj r) c a = if Quotient.mk r a = c then M.p a else 0 := by
  unfold Visibility.SBM.part
  by_cases h : Quotient.mk r a = c
  · rw [ite_eq_left h, ite_eq_left (show (proj r).val a = c from h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (proj r).val a = c from h)]

theorem mass_eq (r : Setoid L) (c : Quotient r) :
    (M.sbm.coarsePrior (proj r)).weight c = M.mass r c := by
  unfold mass
  rw [sum_filter]
  exact Finset.sum_congr rfl fun a _ => M.part_eq r c a

theorem _root_.VisiblePartition.sbm_ext {N N' : SBM L} (h₁ : N.prior = N'.prior)
    (h₂ : N.kernel = N'.kernel) : N = N' := by
  obtain ⟨⟨p, k, _, _⟩, _⟩ := N
  obtain ⟨⟨p', k', _, _⟩, _⟩ := N'
  obtain rfl : p = p' := h₁
  obtain rfl : k = k' := h₂
  rfl

theorem quotient_eq (r : Setoid L) : (M.quotient r).sbm = M.sbm.quotient (proj r) := by
  refine sbm_ext (Astra.FiniteLaw.weights_ext fun c => (M.mass_eq r c).symm) ?_
  funext c d
  change (∑ a with Quotient.mk r a = c, ∑ b with Quotient.mk r b = d,
      M.p a * M.p b * M.B a b) / (M.mass r c * M.mass r d) =
    ∑ a, M.sbm.part (proj r) c a / (M.sbm.coarsePrior (proj r)).weight c *
      ∑ b, M.sbm.part (proj r) d b / (M.sbm.coarsePrior (proj r)).weight d * M.B a b
  have hc := (M.mass_pos r c).ne'
  have hd := (M.mass_pos r d).ne'
  rw [M.mass_eq, M.mass_eq, sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [M.part_eq]
  by_cases ha : Quotient.mk r a = c
  · rw [ite_eq_left ha, ite_eq_left ha, sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [M.part_eq]
    by_cases hb : Quotient.mk r b = d
    · rw [ite_eq_left hb, ite_eq_left hb]
      field_simp
    · rw [ite_eq_right hb, ite_eq_right hb]
      simp
  · rw [ite_eq_right ha, ite_eq_right ha]
    simp

theorem row_eq (r : Setoid L) (a : L) (c : Quotient r) :
    M.sbm.row (proj r) a c = ∑ b with Quotient.mk r b = c, M.p b * M.B a b := by
  unfold Visibility.SBM.row
  rw [sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [M.part_eq]
  by_cases hb : Quotient.mk r b = c
  · rw [ite_eq_left hb, ite_eq_left hb]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb, zero_mul]

theorem equitable_iff (r : Setoid L) : M.Equitable r ↔ M.sbm.Equitable (proj r) := by
  unfold Equitable Visibility.SBM.Equitable
  simp only [M.row_eq, proj_eq]

theorem quotient_F (r : Setoid L) (ht : 0 < t) :
    (M.quotient r).F t = (M.sbm.quotient (proj r)).F t := by
  rw [(M.quotient r).F_eq ht, M.quotient_eq]

theorem quotient_slope (r : Setoid L) (ht : 0 < t) :
    (M.quotient r).slope t = (M.sbm.quotient (proj r)).rightSlope t := by
  rw [(M.quotient r).slope_eq ht, M.quotient_eq]

/-! ### The two partitions -/

theorem left_classes (t : ℝ) : M.sbm.Classes (proj (M.sbm.leftRel t)) (M.sbm.leftLaw t).val :=
  fun a b => proj_eq _ a b

theorem now_classes (t : ℝ) : M.sbm.Classes (proj (M.sbm.nowRel t)) (M.sbm.rightLaw t).val :=
  fun a b => proj_eq _ a b

theorem left_greatest (ht : 0 < t) :
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t} (M.sbm.leftRel t) := by
  have he := M.sbm.classes_equitable _ ht (M.sbm.left_max ht).1 (M.left_classes t)
  constructor
  · refine ⟨(M.equitable_iff _).mpr he, ?_⟩
    rw [M.quotient_F _ ht, M.F_eq ht]
    exact (M.sbm.left_test _ ht he).mpr fun a b h => (proj_eq _ a b).mp h
  · rintro r ⟨h₁, h₂⟩
    rw [M.quotient_F _ ht, M.F_eq ht] at h₂
    exact Setoid.le_def.mpr fun {a b} h =>
      (M.sbm.left_test _ ht ((M.equitable_iff r).mp h₁)).mp h₂ a b ((proj_eq r a b).mpr h)

theorem now_greatest (ht : 0 < t) :
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t ∧
      (M.quotient r).slope t = M.slope t} (M.sbm.nowRel t) := by
  have he := M.sbm.classes_equitable _ ht (M.sbm.right_max ht).1 (M.now_classes t)
  constructor
  · refine ⟨(M.equitable_iff _).mpr he, ?_⟩
    rw [M.quotient_F _ ht, M.F_eq ht, M.quotient_slope _ ht, M.slope_eq ht]
    exact (M.sbm.now_test _ ht he).mpr fun a b h => (proj_eq _ a b).mp h
  · rintro r ⟨h₁, h₂⟩
    rw [M.quotient_F _ ht, M.F_eq ht, M.quotient_slope _ ht, M.slope_eq ht] at h₂
    exact Setoid.le_def.mpr fun {a b} h =>
      (M.sbm.now_test _ ht ((M.equitable_iff r).mp h₁)).mp h₂ a b ((proj_eq r a b).mpr h)

theorem VMinus_eq (ht : 0 < t) : M.VMinus t = M.sbm.leftRel t :=
  (M.left_greatest ht).isLUB.sSup_eq

theorem V_eq (ht : 0 < t) : M.V t = M.sbm.nowRel t := (M.now_greatest ht).isLUB.sSup_eq

/-- Just above every density the partition does not change. -/
theorem V_above (ht : 0 < t) :
    ∃ b, t < b ∧ ∀ s ∈ Set.Ioo t b, M.sbm.leftRel s = M.sbm.leftRel b ∧ M.V s = M.sbm.leftRel b := by
  obtain ⟨b, hb, h⟩ := M.sbm.right_classes ht
  refine ⟨b, hb, fun s hs => ⟨h s ⟨hs.1, hs.2.le⟩, ?_⟩⟩
  have hs₀ := ht.trans hs.1
  rw [M.V_eq hs₀]
  refine le_antisymm ?_ (M.sbm.now_left hs₀ hs.2)
  exact (M.sbm.left_now hs₀).trans_eq (h s ⟨hs.1, hs.2.le⟩)

end Model
end VisiblePartition

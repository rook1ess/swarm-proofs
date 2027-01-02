module
public import Visibility.RateDecay

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Geometric decay of the iterates, from the moments of the second minors. -/
namespace Inside
open MeasureTheory SBM Leaf Walk Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K T : ℝ} {k : ℕ} {a : Law L}

/-- A bound on paths of class messages passes to the mean. -/
theorem class_integral (ha : Classy M π a) {F G : Children L k → ℝ} (hF : Continuous F)
    (hG : Continuous G) (h : ∀ w, (∀ i, blur M π (w i) = w i) → |F w| ≤ G w) :
    |∫ w, F w ∂draws a k| ≤ ∫ w, G w ∂draws a k := by
  rw [ha.paths hF,ha.paths hG]
  have hl : Continuous (M.liftAll (k := k) π) :=
    continuous_pi fun i => (M.lift_cont π).comp (continuous_apply i)
  have h₁ := norm_integral_le_integral_norm (μ := draws (projection π a) k)
    fun w => F (M.liftAll π w)
  rw [Real.norm_eq_abs] at h₁
  apply h₁.trans
  apply integral_mono (compact_int (hF.comp hl).norm) (compact_int (hG.comp hl))
  intro w
  apply h
  intro i
  change M.liftMsg π (aggregate π (M.liftMsg π (w i))) = M.liftMsg π (w i)
  rw [aggregate_lift]

omit [Fintype C] [DecidableEq C] in
theorem minors_cont : Continuous (minors M (k := k)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (minor_cont M i a).abs

/-- The size of the second minors of a path relative to its weight. -/
def excess (M : SBM L) (d b : ℝ) (w : Children L (k+1)) : ℝ :=
  minors M (drop w)^2/base M d b w^3

theorem excess_cont (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    Continuous (excess M d b (k := k)) := by
  have h₁ : Continuous fun w : Children L (k+1) => minors M (drop w) :=
    minors_cont.comp drop_cont
  have h₂ : Continuous fun w : Children L (k+1) => base M d b w :=
    continuous_const.mul ((total_cont M).comp drop_cont)
  exact (h₁.pow 2).div (h₂.pow 3) fun w => (pow_pos (base_pos hd hw w) 3).ne'

theorem excess_nonneg (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (w : Children L (k+1)) : 0 ≤ excess M d b w :=
  div_nonneg (sq_nonneg _) (pow_pos (base_pos hd hw w) 3).le

theorem excess_energy (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (w : Children L (k+1)) : excess M d b w ≤ (Fintype.card L:ℝ)^4/share L d b^3*
      ∑ i : L × L, ∑ e : L × L, Walk.energy M (drop w) i e := by
  obtain ⟨c,-⟩ := SBM.some_pos (w 0)
  have : Nonempty L := ⟨c⟩
  have hb : 0 < b := hd.trans_le ((hw c c).1.trans (hw c c).2)
  have hs := share_pos (L := L) hd hb
  have ht := total_pos M (drop w)
  have h : ∑ i : L × L, ∑ e : L × L, Walk.energy M (drop w) i e =
      (∑ i : L × L, ∑ e : L × L, minor M (drop w) i e^2)/Walk.total M (drop w)^3 := by
    simp only [Walk.energy,Finset.sum_div]
  rw [h]
  unfold excess base
  calc
    _ ≤ (Fintype.card L:ℝ)^4*(∑ i : L × L, ∑ a : L × L, minor M (drop w) i a^2)/
        (share L d b*Walk.total M (drop w))^3 :=
      div_le_div_of_nonneg_right (minors_sq (drop w)) (by positivity)
    _ = _ := by
      field_simp

theorem energy_mean (a : Law L) (k : ℕ) :
    ∫ w : Children L (k+1), (∑ i : L × L, ∑ e : L × L, Walk.energy M (drop w) i e) ∂draws a (k+1) =
      ∑ i : L × L, ∑ e : L × L, Walk.moment M a k i e := by
  have hc : Continuous fun p : Children L k => ∑ i : L × L, ∑ e : L × L, Walk.energy M p i e :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun e _ => Walk.energy_cont M i e
  have hc' : Continuous fun w : Children L (k+1) =>
      ∑ i : L × L, ∑ e : L × L, Walk.energy M (drop w) i e := hc.comp drop_cont
  rw [Rate.draws_eval a hc']
  have hp (x : Msg L) (q : Children L k) : drop (prepend x q) = q := rfl
  simp only [hp,integral_const,probReal_univ,one_smul]
  rw [integral_finsetSum _ fun i _ => compact_int
    (continuous_finsetSum _ fun e _ => Walk.energy_cont M i e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun e _ => compact_int (Walk.energy_cont M i e)]
  rfl

/-- Below the critical density the second minors decay geometrically. -/
theorem excess_mean (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hT : 0 < T)
    (hB : Walk.Bounded M T a) : ∃ E : ℝ, 0 ≤ E ∧ ∀ k : ℕ,
      ∫ w, excess M d b w ∂draws a (k+1) ≤ E/T^k := by
  obtain ⟨B,hB⟩ := hB
  let q : ℝ := Fintype.card L
  let E := q^4/share L d b^3*(q^4*max B 0)
  have hs : 0 ≤ share L d b := by unfold share;positivity
  refine ⟨E,by unfold E;positivity,fun k => ?_⟩
  have hc : Continuous fun w : Children L (k+1) => q^4/share L d b^3*
      ∑ i : L × L, ∑ e : L × L, Walk.energy M (drop w) i e :=
    continuous_const.mul ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun e _ =>
      Walk.energy_cont M i e).comp drop_cont)
  have h₁ := integral_mono (μ := draws a (k+1)) (compact_int (excess_cont hd hw))
    (compact_int hc) (excess_energy hd hw)
  apply h₁.trans
  rw [integral_const_mul,energy_mean]
  have h₂ (i e : L × L) : Walk.moment M a k i e ≤ max B 0/T^k := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (hB k i e).trans (le_max_left _ _)
  calc
    _ ≤ q^4/share L d b^3*(∑ _ : L × L, ∑ _ : L × L, max B 0/T^k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => h₂ i e)
        (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul]
      push_cast
      unfold E
      change _*(q*q*(q*q*_)) = _
      ring

/-- Quadratic functions of the hidden part decay along the recursion. -/
theorem quad_decay (he : M.Equitable π) (hM : Margins M d b ρ) (ha : Classy M π a)
    (hT : 0 < T) (hB : Walk.Bounded M T a) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (k : ℕ) (K : ℝ)
      (φ : L → L → C(Msg L,ℝ)), 0 ≤ K → (∀ c e, Soft K (φ c e)) → ∀ v,
      |quad M π ((next₂ M π a)^[k+1] φ) v| ≤ E*K/T^k*rough M π v^2 := by
  have hd := hM.low
  have hw := hM.kernel
  obtain ⟨E,hE,h⟩ := excess_mean hd hw hT hB
  refine ⟨E,hE,fun k K φ hK hφ v => ?_⟩
  rw [quad_iterate he ha]
  have h₁ := class_integral ha (G := fun w => K*rough M π v^2*excess M d b w)
    (path_cont (quad M π φ) v) (continuous_const.mul (excess_cont (k := k) hd hw))
    fun w hc => path_quad he hd hw hK hφ hc v
  apply h₁.trans
  rw [integral_const_mul]
  calc
    _ ≤ K*rough M π v^2*(E/T^k) := mul_le_mul_of_nonneg_left (h k) (by positivity)
    _ = _ := by ring

/-- Linear functions of the hidden part approach constant coefficients. -/
theorem lin_decay (he : M.Equitable π) (hM : Margins M d b ρ) (ha : Classy M π a)
    (hT : 0 < T) (hB : Walk.Bounded M T a) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (k : ℕ) (K : ℝ)
      (ψ : L → C(Msg L,ℝ)), 0 ≤ K → (∀ c, Soft K (ψ c)) → ∃ κ : L → ℝ, ∀ v,
      |lin M π ((next M π a)^[k+1] ψ) v-∑ c, hide M π v.val c*κ c| ≤
        E*K/T^k*rough M π v := by
  have hd := hM.low
  have hw := hM.kernel
  obtain ⟨E,hE,h⟩ := excess_mean hd hw hT hB
  refine ⟨E,hE,fun k K ψ hK hψ => ⟨fun c => ∫ w, pathCoef M π ψ w c ∂draws a (k+1),fun v => ?_⟩⟩
  have hr := rough_nonneg M π v
  have hc₁ := path_cont (M := M) (k := k+1) (lin M π ψ) v
  have hc₂ (c : L) : Continuous fun w : Children L (k+1) =>
      hide M π v.val c*pathCoef M π ψ w c :=
    continuous_const.mul (pathCoef_cont (M := M) (π := π) ψ c)
  have hc₃ : Continuous fun w : Children L (k+1) => ∑ c, hide M π v.val c*pathCoef M π ψ w c :=
    continuous_finsetSum _ fun c _ => hc₂ c
  have hs : ∑ c, hide M π v.val c*(∫ w, pathCoef M π ψ w c ∂draws a (k+1)) =
      ∫ w, ∑ c, hide M π v.val c*pathCoef M π ψ w c ∂draws a (k+1) := by
    rw [integral_finsetSum _ fun c _ => compact_int (hc₂ c)]
    exact Finset.sum_congr rfl fun c _ => (integral_const_mul _ _).symm
  rw [lin_iterate he ha,hs,← integral_sub (compact_int hc₁) (compact_int hc₃)]
  have h₁ := class_integral ha (G := fun w => K*rough M π v*excess M d b w)
    (F := fun w => Walk.weight M w v*lin M π ψ (send M w v)-
      ∑ c, hide M π v.val c*pathCoef M π ψ w c)
    (hc₁.sub hc₃) (continuous_const.mul (excess_cont (k := k) hd hw))
    fun w hc => path_lin he hd hw hK hψ hc v
  apply h₁.trans
  rw [integral_const_mul]
  calc
    _ ≤ K*rough M π v*(E/T^k) := mul_le_mul_of_nonneg_left (h k) (by positivity)
    _ = _ := by ring

end Inside
end Visibility

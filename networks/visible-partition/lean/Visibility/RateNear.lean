module
public import Visibility.RateRead
public import Visibility.ProbeReduction
public import Visibility.QuadraticProbe
public import Visibility.RiskControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Two approximate fixed points with the same entropies cannot be much further
apart than the size of their residuals.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u v
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t : ℝ} {m : ℕ}

theorem join_letters {P : Msg L → Prop} {p q : Children L m} {z : Msg L}
    (hp : ∀ i, P (p i)) (hz : P z) (hq : ∀ i, P (q i)) (i : Fin (m+(m+1))) :
    P (Walk.join p z q i) := by
  unfold Walk.join
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hp j
  · rw [Fin.append_right]
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [prepend,Fin.cons_zero] using hz
    · simp only [prepend,Fin.cons_succ]
      exact hq j.rev

/-! Decay of the deviations with the length of the path. -/

theorem minor_decay (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (p : Children L m)
    (i a : L × L) :
    |minor M p i a| ≤ total M p^2*((1-d/b)^m*(b/d-d/b)) := by
  have h₀ := (Walk.entry_pos M p i.1 a.2)
  have h₁ := (Walk.entry_pos M p i.2 a.2)
  have hh := odds_decay M hd hw p (vertex a.1) (vertex a.2) (vertex i.1) (vertex i.2)
  have he : minor M p i a = (Walk.entry M p i.1 a.2*Walk.entry M p i.2 a.2)*
      (odds M p (vertex a.1) (vertex a.2) (vertex i.1)-
        odds M p (vertex a.1) (vertex a.2) (vertex i.2)) := by
    change Walk.entry M p i.1 a.1*Walk.entry M p i.2 a.2-
      Walk.entry M p i.1 a.2*Walk.entry M p i.2 a.1 =
      (Walk.entry M p i.1 a.2*Walk.entry M p i.2 a.2)*
        (Walk.entry M p i.1 a.1/Walk.entry M p i.1 a.2-
          Walk.entry M p i.2 a.1/Walk.entry M p i.2 a.2)
    field_simp
  rw [he,abs_mul,abs_of_pos (mul_pos h₀ h₁),sq]
  exact mul_le_mul (mul_le_mul (entry_le M p _ _) (entry_le M p _ _) h₁.le (total_pos M p).le)
    hh (abs_nonneg _) (mul_nonneg (total_pos M p).le (total_pos M p).le)

def decayCost (L : Type*) [Fintype L] (d b : ℝ) :=
  b/d*(sizeFactor L d b^2*((Fintype.card (L × L):ℝ)*(b/d-d/b)))

theorem spread_decay (hd : 0 < d) (hb : d ≤ b) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (p : Children L m) : spread M p d b ≤ decayCost L d b*(1-d/b)^m := by
  have hb' := hd.trans_le hb
  have hT := total_pos M p
  have hq : 0 ≤ 1-d/b := sub_nonneg.mpr ((div_le_one hb').mpr hb)
  have hz : 0 ≤ b/d-d/b := by
    have h₁ : d/b ≤ 1 := (div_le_one hb').mpr hb
    have h₂ : 1 ≤ b/d := (one_le_div hd).mpr hb
    linarith only [h₁,h₂]
  let c := (1-d/b)^m*(b/d-d/b)
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg hq m) hz
  have hE : sumEnergy M p ≤ (Fintype.card (L × L):ℝ)^2*(c^2*total M p) := by
    have h (i a : L × L) : Walk.energy M p i a ≤ c^2*total M p := by
      have hm := pow_le_pow_left₀ (abs_nonneg _) (minor_decay hd hw p i a) 2
      rw [sq_abs] at hm
      unfold Walk.energy
      rw [div_le_iff₀ (pow_pos hT 3)]
      apply hm.trans_eq
      unfold c
      ring
    unfold sumEnergy
    apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => h i a).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have hs : √(sumEnergy M p/total M p) ≤ (Fintype.card (L × L):ℝ)*c := by
    rw [Real.sqrt_le_left (by positivity),div_le_iff₀ hT]
    apply hE.trans_eq
    ring
  have h₁ := sq_nonneg (sizeFactor L d b)
  have h₂ : 0 < b/d := div_pos hb' hd
  unfold spread
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h₁) h₂.le).trans_eq
  unfold decayCost c
  ring

theorem energy_spread (hd : 0 < d) (p : Children L m) :
    total M p*spread M p d b^2 = (b/d)^2*sizeFactor L d b^4*sumEnergy M p := by
  have hT := (total_pos M p).ne'
  unfold spread
  rw [mul_pow,mul_pow,sq_sqrt (div_nonneg (sumEnergy_nonneg M p) (total_pos M p).le)]
  field_simp

variable {ι : Type*} {S : Data M ι} {U : Ultrafilter ι} {hd : 0 < d}
  {ξ : M.Domain} {e : ι → ℝ}

section
variable {R : (L → ℝ) → ℝ}
  (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), ∀ g, Box d b g →
    |S.hat hd b r i (lam g)-R g| ≤ ε)
  (hR' : ∀ {X : Type u} [TopologicalSpace X] {g : X → L → ℝ}, (∀ a, Continuous fun x => g x a) →
    (∀ x, Box d b (g x)) → Continuous fun x => R (g x))

include hR in
theorem Close.shape_point (h : Close S U hd b r t ξ e) (hb : d ≤ b)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (v : Msg L) (p : Children L m) :
    Tendsto (fun i => S.hat hd b r i (defect M p v)) U (𝓝 (shape M R v p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.shape_limit hR hb hw (m := m) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi v p).trans_lt (half_lt_self hε)

def cubicCost (d ζ q : ℝ) := (2/(ζ*q^2)+4)/d

include hR in
/-- For letters of the support only the term of third order remains. -/
theorem Close.shape_bound (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) {ζ : ℝ} (hζ : 0 < ζ) (hz' : ∀ a, ζ ≤ z.val a)
    (v : Msg L) {p : Children L m} (hp : ∀ j, p j ∈ ξ.val.toMeasure.support)
    (hx : spread M p d b*r ≤ 1/2) :
    |shape M R v p| ≤ cubicCost d ζ (d/b)*total M p*(spread M p d b*r)^3 := by
  have hb' := hd.trans hb
  let x := spread M p d b*r
  have hx₀ : 0 ≤ x := mul_nonneg (spread_nonneg M p hd hb.le) (zero_lt_one.trans hr).le
  obtain ⟨Φ,_,hu,hΦ⟩ := h.zero_words ht hb hr hs hw (m+(m+1))
  have h₀ : Φ (Walk.join p z p) = 0 := hΦ _ (join_letters hp hz hp)
  have h₁ : Tendsto (fun i => |pair (S.hat hd b r i) (S.hat hd b r i)
      (pathEntropy M (Walk.join p z p))|) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu (ε/2) (half_pos hε)] with i hi
    have hq := hi (Walk.join p z p)
    rw [h₀,sub_zero] at hq
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact hq.trans_lt (half_lt_self hε)
  have h₂ : Tendsto (fun i => total M p/d*
      (√(2*(|pair (S.hat hd b r i) (S.hat hd b r i) (pathEntropy M (Walk.join p z p))|/bulk M p z+
        2*x^6))/(ζ*(d/b)^2)+4*x^3)) U
      (𝓝 (total M p/d*(√(2*(0/bulk M p z+2*x^6))/(ζ*(d/b)^2)+4*x^3))) :=
    (((((h₁.div_const _).add_const _).const_mul 2).sqrt.div_const _).add_const _).const_mul _
  have h₃ := le_of_tendsto_of_tendsto (h.shape_point hR hb.le hw v p).abs h₂
    (Eventually.of_forall fun i => defect_bound M p z (S.hat_kills hd b r i) hd hb.le hr.le hw
      hζ hz' hx (h.hat_radius hb.le hr.le i) v)
  apply h₃.trans_eq
  have hq : √(2*(0/bulk M p z+2*x^6)) = 2*x^3 := by
    rw [zero_div,zero_add,show 2*(2*x^6) = (2*x^3)^2 by ring]
    exact sqrt_sq (by positivity)
  rw [hq]
  unfold cubicCost
  change _ = (2/(ζ*(d/b)^2)+4)/d*total M p*x^3
  ring

def scoreTotal (L : Type*) [Fintype L] (C : ℝ) := ∑ _i : L × L, ∑ _a : L × L, C

include hR hR' in
/-- The limits of the Jensen differences of the one-step path are zero. -/
theorem Close.shape_zero (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) (hz' : Interior z) (hB : Bounded M t ξ.val)
    (v : Msg L) : shape M R v (Fin.elim0 : Children L 0) = 0 := by
  classical
  have hb' := hd.trans hb
  have hr' := zero_lt_one.trans hr
  obtain ⟨C,hC⟩ := hB
  obtain ⟨a₀,_⟩ := SBM.some_pos z
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ z.val ⟨a₀,Finset.mem_univ _⟩
  have hζ : 0 < z.val a := hz' a
  let q := 1-d/b
  have hq₀ : 0 ≤ q := sub_nonneg.mpr ((div_le_one hb').mpr hb.le)
  have hq₁ : q < 1 := sub_lt_self _ (div_pos hd hb')
  let A := cubicCost d (z.val a) (d/b)*(r^3*((b/d)^2*sizeFactor L d b^4)*decayCost L d b)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hsmall : ∀ᶠ m : ℕ in atTop, decayCost L d b*q^m*r ≤ 1/2 := by
    have hh := (hpow.const_mul (decayCost L d b)).mul_const r
    rw [mul_zero,zero_mul] at hh
    exact hh.eventually_le_const (by norm_num)
  have hA : 0 ≤ cubicCost d (z.val a) (d/b) := by unfold cubicCost;positivity
  have hlim : Tendsto (fun m : ℕ => A*q^m*scoreTotal L C) atTop (𝓝 0) := by
    have hh := (hpow.const_mul A).mul_const (scoreTotal L C)
    simpa only [mul_zero,zero_mul] using hh
  have hle : |shape M R v (Fin.elim0 : Children L 0)| ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hsmall] with m hm
    have hsp (p : Children L m) : spread M p d b*r ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (spread_decay hd hb.le hw p) hr'.le).trans hm
    have hpoint : ∀ᵐ p ∂draws ξ.val m, |shape M R v p| ≤ A*q^m*sumEnergy M p := by
      filter_upwards [children_ae ξ.val m] with p hp
      apply (h.shape_bound hR ht hb hr hs hw hz hζ (fun i => ha i (Finset.mem_univ i)) v hp
        (hsp p)).trans
      have h₁ := spread_decay hd hb.le hw p
      have h₂ := energy_spread (M := M) (b := b) hd p
      have h₃ := sumEnergy_nonneg M p
      calc
        _ = cubicCost d (z.val a) (d/b)*(r^3*(total M p*spread M p d b^2)*spread M p d b) := by ring
        _ = cubicCost d (z.val a) (d/b)*(r^3*((b/d)^2*sizeFactor L d b^4*sumEnergy M p)*
            spread M p d b) := by rw [h₂]
        _ ≤ cubicCost d (z.val a) (d/b)*(r^3*((b/d)^2*sizeFactor L d b^4*sumEnergy M p)*
            (decayCost L d b*q^m)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply mul_le_mul_of_nonneg_left h₁
          have hf := sizeFactor_nonneg L d b
          positivity
        _ = _ := by unfold A;ring
    rw [h.shape_iterate hR hR' ht hb hr hs hw v m,abs_mul,abs_of_pos (pow_pos ht m)]
    have hc := shape_cont hR' hw v (m := m)
    have h₁ : |∫ p, shape M R v p ∂draws ξ.val m| ≤ A*q^m*∫ p, sumEnergy M p ∂draws ξ.val m := by
      apply (abs_integral_le_integral_abs).trans
      rw [← integral_const_mul]
      exact integral_mono_ae (compact_int hc.abs)
        (compact_int (continuous_const.mul (sumEnergy_cont M))) hpoint
    have h₂ : t^m*∫ p, sumEnergy M p ∂draws ξ.val m ≤ scoreTotal L C := by
      rw [integrated_score]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hC m i l
    have hA' : 0 ≤ A*q^m := by
      have hf := sizeFactor_nonneg L d b
      have hdc : 0 ≤ decayCost L d b := by
        have h₁ : d/b ≤ 1 := (div_le_one hb').mpr hb.le
        have h₂ : 1 ≤ b/d := (one_le_div hd).mpr hb.le
        have h₃ : 0 ≤ b/d-d/b := by linarith only [h₁,h₂]
        unfold decayCost
        positivity
      have hq' := pow_nonneg hq₀ m
      unfold A
      positivity
    calc
      _ ≤ t^m*(A*q^m*∫ p, sumEnergy M p ∂draws ξ.val m) :=
        mul_le_mul_of_nonneg_left h₁ (pow_pos ht m).le
      _ = A*q^m*(t^m*∫ p, sumEnergy M p ∂draws ξ.val m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hA'
  exact abs_nonpos_iff.mp hle

include hR hR' in
theorem Close.link_read (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) (hz' : Interior z) (hB : Bounded M t ξ.val)
    (v : Msg L) : R (columnMean M v) = ∑ a, v.val a*R (columnMean M (vertex a)) := by
  have hh := h.shape_zero hR hR' ht hb hr hs hw hz hz' hB v
  simp only [shape,Walk.weight,Walk.send,one_mul] at hh
  exact (sub_eq_zero.mp hh).symm
end

end Rate
end Visibility

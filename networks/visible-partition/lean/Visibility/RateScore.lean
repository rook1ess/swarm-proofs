module
public import Visibility.RatePalin
public import Visibility.RateThin

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
One side of the paired path entropy is integrated against a signed functional.
If all entropy readouts of this functional are almost nonnegative, adding a
letter to the path changes the two averages by a bounded factor only.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
variable {L : Type*} [Fintype L] (M : SBM L) {d b r t e : ℝ} {μ ν : Law L} {D : Dual L}
  {k : ℕ}

def pull (D : Dual L) (q : Children L k) : C(Msg L,ℝ) := partialMap D (pathEntropy M q)

def rowAt (q : Children L k) (u : Msg L) (a : L) := value M q u (vertex a)

theorem row_linear (q : Children L k) (u v : Msg L) :
    linearTest (rowAt M q u) v = value M q u v :=
  (mix_eq _ _).symm.trans (column_mix M q u v)

theorem pull_eval (D : Dual L) (q : Children L k) (u : Msg L) :
    pull M D q u = D (lam (rowAt M q u)) := by
  change D ((pathEntropy M q).curry u) = _
  congr 1
  ext v
  change Λ (value M q u v) = Λ (linearTest (rowAt M q u) v)
  rw [row_linear]

theorem pull_step (hk : Kills D) (q : Children L k) (w : Msg L) :
    (childAction M (pull M D q)).curry w = pull M D (prepend w q) := by
  ext u
  change M.link w u*pull M D q (attach M w u) = _
  rw [pull_eval,pull_eval]
  symm
  apply kills_scale hk (M.link_pos w u)
  · intro v
    rw [row_linear]
    exact value_pos M _ _ _
  intro v
  change Λ (linearTest (rowAt M (prepend w q) u) v) = _
  rw [row_linear,row_linear,value_prepend]

theorem pull_lower (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (he : 0 ≤ e) (hp : ∀ g, Box d b g → -e ≤ D (lam g)) (q : Children L k) (u : Msg L) :
    -(b^k*e) ≤ pull M D q u := by
  let g := fun a => M.field a (send M (flip q) u)
  have hg : Box d b g := fun a => range_mean (hw a) _
  have hc := weight_pos M (Walk.flip q) u
  have hr (v : Msg L) : linearTest (rowAt M q u) v = weight M (Walk.flip q) u*linearTest g v := by
    have h (a : L) : rowAt M q u a = weight M (Walk.flip q) u*g a := by
      change value M q u (vertex a) = _
      rw [← value_flip]
      exact row_field M (Walk.flip q) u a
    unfold linearTest
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [h,mul_assoc]
  have hv : D (lam (rowAt M q u)) = weight M (Walk.flip q) u*D (lam g) := by
    apply kills_scale hk hc (fun v => base_pos hd hg v)
    intro v
    change Λ (linearTest (rowAt M q u) v) = _
    rw [hr]
  rw [pull_eval,hv]
  have h₁ := mul_le_mul_of_nonneg_left (hp g hg) hc.le
  have h₂ := mul_le_mul_of_nonneg_right
    (weight_le M (fun i j => (hw i j).2) (Walk.flip q) u) he
  linarith only [h₁,h₂]

theorem extra_pull (hk : Kills D) (q : Children L k) (w : Msg L) :
    extra M μ (pull M D q) w = pair (action μ) D (pathEntropy M (prepend w q)) := by
  change action μ ((childAction M (pull M D q)).curry w) = _
  rw [pull_step M hk]
  rfl

theorem diff_pull (hk : Kills D) (q : Children L k) (w : Msg L) :
    childDiff M μ ν (pull M D q) w = pair (gap ν μ) D (pathEntropy M (prepend w q)) := by
  change gap ν μ ((childAction M (pull M D q)).curry w) = _
  rw [pull_step M hk]
  rfl

theorem extra_shift (f : C(Msg L,ℝ)) {c : ℝ} (hc : 0 ≤ c) (w : Msg L) :
    extra M μ f w ≤ extra M μ (f+c • (1:C(Msg L,ℝ))) w := by
  rw [extra_apply,extra_apply]
  apply integral_mono (compact_int ((childAction M f).curry w).continuous)
    (compact_int ((childAction M (f+c • (1:C(Msg L,ℝ)))).curry w).continuous)
  intro u
  apply mul_le_mul_of_nonneg_left _ (M.link_pos w u).le
  change f _ ≤ f _+c*1
  linarith only [hc]

theorem link_price (w : Msg L) :
    (childAction M (1:C(Msg L,ℝ))).curry w = price (columnMean M w) := by
  ext u
  change M.link w u*1 = linearTest (columnMean M w) u
  rw [mul_one,column_link]

theorem diff_shift (hk : Kills (gap ν μ)) (f : C(Msg L,ℝ)) (c : ℝ) (w : Msg L) :
    childDiff M μ ν (f+c • (1:C(Msg L,ℝ))) w = childDiff M μ ν f w := by
  change gap ν μ ((childAction M (f+c • (1:C(Msg L,ℝ)))).curry w) =
    gap ν μ ((childAction M f).curry w)
  have he : (childAction M (f+c • (1:C(Msg L,ℝ)))).curry w =
      (childAction M f).curry w+c • (childAction M (1:C(Msg L,ℝ))).curry w := by
    ext u
    change M.link w u*(f _+c*1) = M.link w u*f _+c*(M.link w u*1)
    ring
  rw [he,map_add,map_smul,link_price,hk.price,smul_zero,add_zero]

theorem eval_shift (f : C(Msg L,ℝ)) (c : ℝ) (ρ : Law L) :
    Star.eval (f+c • (1:C(Msg L,ℝ))) ρ = Star.eval f ρ+c := by
  change action ρ (f+c • (1:C(Msg L,ℝ))) = action ρ f+c
  have h₁ : action ρ (1:C(Msg L,ℝ)) = 1 := by
    change ∫ _ : Msg L, (1:ℝ) ∂ρ.toMeasure = 1
    rw [integral_const,probReal_univ,one_smul]
  rw [map_add,map_smul,h₁,smul_eq_mul,mul_one]

theorem eval_mono {f g : C(Msg L,ℝ)} (h : ∀ u, f u ≤ g u) (ρ : Law L) :
    Star.eval f ρ ≤ Star.eval g ρ :=
  integral_mono (compact_int f.continuous) (compact_int g.continuous) h

variable (J : ℕ) {Y : Type*} [Fintype Y] (W : Side L Y)

/-- The first law loses only the factor for one more child. -/
theorem letter_first (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (ht : 0 ≤ t) (hm : M.HasPrior μ) (he : 0 ≤ e) (hp : ∀ g, Box d b g → -e ≤ D (lam g))
    (q : Children L k) :
    t*thinMass M J t μ*Star.eval (extra M μ (pull M D q)) (thin M J W ht μ) ≤
      (J+1)*(pair (action (W.update M ht hm)) D (pathEntropy M q)+b^k*e) := by
  obtain ⟨i,_⟩ := SBM.some_pos M.centre
  have hb := hd.trans_le ((hw i i).1.trans (hw i i).2)
  have hc : 0 ≤ b^k*e := by positivity
  let f := pull M D q+(b^k*e) • (1:C(Msg L,ℝ))
  have hf (u : Msg L) : 0 ≤ f u := by
    have h := pull_lower M hk hd hw he hp q u
    change 0 ≤ pull M D q u+b^k*e*1
    linarith only [h]
  have hZ := thin_mass_pos M J ht (μ := μ)
  have h₁ := thin_extra M J W ht hm hf
  have h₂ := eval_mono (extra_shift M (μ := μ) (pull M D q) hc) (thin M J W ht μ)
  rw [thin_eval M J W ht μ (extra M μ f),le_div_iff₀ hZ] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht
  rw [eval_shift] at h₁
  change t*thinSum M J W t (extra M μ f) μ ≤
    (J+1)*(pair (action (W.update M ht hm)) D (pathEntropy M q)+b^k*e) at h₁
  apply le_trans _ h₁
  apply le_trans _ h₃
  apply le_of_eq
  ring

theorem letter_second (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (he : 0 ≤ e)
    (hp : ∀ g, Box d b g → -e ≤ D (lam g)) (q : Children L k) :
    t*thinMass M J t μ*Star.eval (childDiff M μ ν (pull M D q)) (thinMean M J W ht hm hn) ≤
      pair (action (W.update M ht hn)) D (pathEntropy M q)+b^k*e := by
  let f := pull M D q+(b^k*e) • (1:C(Msg L,ℝ))
  have hf (u : Msg L) : 0 ≤ f u := by
    have h := pull_lower M hk hd hw he hp q u
    change 0 ≤ pull M D q u+b^k*e*1
    linarith only [h]
  have hZ := thin_mass_pos M J ht (μ := μ)
  have hg : childDiff M μ ν f = childDiff M μ ν (pull M D q) := by
    ext w
    exact diff_shift M (kills_gap M hn hm) _ _ w
  have h₁ := thin_diff M J W ht hm hn hf
  rw [eval_shift,hg] at h₁
  rw [thin_mean_eval]
  apply le_trans (le_of_eq _) h₁
  field_simp

end Rate
end Visibility

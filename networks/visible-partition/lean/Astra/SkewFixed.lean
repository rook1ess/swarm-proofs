module

public import Astra.Skew

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

theorem chooseSmall (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 ≤ x → x ≤ δ → a*x ≤ b := by
  refine ⟨b/(|a|+1),by positivity,fun x hx he => ?_⟩
  exact (mul_le_mul_of_nonneg_right (show a ≤ |a|+1 by linarith [le_abs_self a]) hx).trans
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp he)

theorem seed_third {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L] {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Law L) (a : L) :
    third (seed hz μ) a a a =
      (1-z)*third μ a a a + z*third (reveal L) a a a :=
  seed_int hz μ (f := fun u => bias a u * bias a u * bias a u)
    (((bias_cont _).mul (bias_cont _)).mul (bias_cont _))

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {t z η : ℝ} {μ : Balanced L}

theorem noisy_third (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hf : S.noisy ht hz μ = μ) (hi : Invariant μ.val) (hr : t*S.r^2 ≤ 1)
    (hη : 0 < η) (hx : envelope L * sqSignal μ.val ≤ 1)
    (hx' : S.fourthCap * sqSignal μ.val ≤ 1) (hx'' : spread μ.val ≤ 1) :
    ((1-S.r)*(qreal L-1)) * |S.cub t μ.val| ≤
      (skewConst L η * sqSignal μ.val + (6*qreal L^2*S.fourthCap)*η)*sqSignal μ.val +
      z*(qreal L*(qreal L-1)) := by
  let a : L := Classical.arbitrary L
  have he := S.skew_error hi μ.property ht hr hη hx hx' hx'' a
  let d := third μ.val a a a
  let b := third (S.bpLaw ht μ.property) a a a
  let w := third (reveal L) a a a
  have hw : |w| ≤ qreal L*(qreal L-1) := by
    simpa only [w,vertex_signal,mul_one] using third_bound (invariant_reveal (L := L)) a a a
  have ha : d = (1-z)*b+z*w := by
    have ht' := congrArg (fun x : Balanced L => third x.val a a a) hf
    exact ht'.symm.trans (seed_third hz (S.bpLaw ht μ.property) a)
  let α := t*S.r^3
  have hα : 0 ≤ α := mul_nonneg ht (pow_pos S.hr.1 _).le
  have hα' : α ≤ S.r := by unfold α; rw [pow_succ,← mul_assoc]; exact mul_le_of_le_one_left S.hr.1.le hr
  have hu : |d| ≤ |b-α*d| + S.r * |d| + z*(qreal L*(qreal L-1)) := by
    calc
      _ = |(1-z)*b + z*w| := by rw [← ha]
      _ ≤ |(1-z)*b| + |z*w| := abs_add_le _ _
      _ ≤ |b| + z*(qreal L*(qreal L-1)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2)]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hz.1))
          (mul_le_mul_of_nonneg_left hw hz.1)
      _ ≤ _ := by
        have h' := abs_sub_le b (α*d) 0
        simp only [sub_zero,abs_mul,abs_of_nonneg hα] at h'
        linarith [mul_le_mul_of_nonneg_right hα' (abs_nonneg d)]
  have hd : |d| = (qreal L-1) * |skew μ.val| := by
    unfold d
    rw [third_sym hi,C_same,abs_mul,abs_of_pos (qlarge L)]
  have hc : |S.cub t μ.val| ≤ |skew μ.val| := by
    change |α * skew μ.val| ≤ _
    rw [abs_mul,abs_of_nonneg hα]
    exact mul_le_of_le_one_left (abs_nonneg _) (hα'.trans S.hr.2.le)
  apply (mul_le_mul_of_nonneg_left hc (mul_pos (sub_pos.mpr S.hr.2) (qlarge L)).le).trans
  rw [mul_assoc,← hd]
  change |b - α*d| ≤ _ at he
  linarith

def seedCost := qreal L/(1-S.r)

omit [DecidableEq L] in
theorem seedCost_pos : 0 < S.seedCost := div_pos (qpos L) (sub_pos.mpr S.hr.2)

theorem skew_small {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t z : ℝ, ∀ ht : 0 ≤ t, ∀ hz : z ∈ Set.Icc (0 : ℝ) 1,
      ∀ μ : Balanced L, S.noisy ht hz μ = μ → Invariant μ.val → t*S.r^2 ≤ 1 →
      sqSignal μ.val ≤ δ → |S.cub t μ.val| ≤ ε*sqSignal μ.val + S.seedCost*z := by
  let m := (1-S.r)*(qreal L-1)
  have hm : 0 < m := mul_pos (sub_pos.mpr S.hr.2) (qlarge L)
  have hhalf := half_pos (mul_pos hm he)
  obtain ⟨η,hη,hη'⟩ := chooseSmall (6*qreal L^2*S.fourthCap) hhalf
  obtain ⟨d,hd,hd'⟩ := chooseSmall (skewConst L η) hhalf
  obtain ⟨d₁,h₁,h₁'⟩ := chooseSmall (envelope L) zero_lt_one
  obtain ⟨d₂,h₂,h₂'⟩ := chooseSmall (qreal L*(qreal L-1)) zero_lt_one
  obtain ⟨d₃,h₃,h₃'⟩ := chooseSmall S.fourthCap zero_lt_one
  refine ⟨min (min d d₁) (min d₂ d₃), by positivity, ?_⟩
  intro t z ht hz μ hf hi hr hx
  simp only [le_min_iff] at hx
  have hu := signal_nonneg μ.val
  have h4 := h₂' _ hu hx.2.1
  rw [← spread_scale] at h4
  have hc := S.noisy_third ht hz hf hi hr hη (h₁' _ hu hx.1.2) (h₃' _ hu hx.2.2) h4
  have hj : skewConst L η*sqSignal μ.val + 6*qreal L^2*S.fourthCap*η ≤ m*ε :=
    by linarith [hη' η hη.le le_rfl,hd' _ hu hx.1.1]
  apply le_of_mul_le_mul_left _ hm
  apply hc.trans
  apply (add_le_add (mul_le_mul_of_nonneg_right hj hu) le_rfl).trans_eq
  unfold m seedCost
  have := sub_pos.mpr S.hr.2
  field_simp

end Sym
end Astra

module
public import Visibility.GroupsTasks
public import Visibility.TailsRefine
public import Visibility.RatePrior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Finite families of messages below fixed laws: they can be refined so that they
come close to the law and still only depend on the classes. -/

set_option linter.unusedSectionVars false

namespace Route
open MeasureTheory Marks SBM Inside
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {a : M.Domain} {t : ℝ}

/-- Almost every message of a fixed law is spread inside the classes as the prior is. -/
theorem even_almost [DecidableEq L] (ht : 0 < t) (ha : M.Fixed t a.val) (hp : M.Classes π a.val) (l : L) :
    ∀ᵐ v ∂a.val.toMeasure, linearTest (hideTest M π l) v = 0 := by
  have hc : Classy M π a.val := classy_of_fixed ht ha hp
  have hq : Continuous fun u : Msg L => (linearTest (hideTest M π l) u)^2 := (linear_cont _).pow 2
  have h₁ : ∫ u, (linearTest (hideTest M π l) u)^2 ∂a.val.toMeasure = 0 := by
    refine (hc.blurred hq).symm.trans ?_
    simp only [← hide_linear,hide_msg,blur_blur,sub_self]
    simp
  have h₂ := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) (compact_int hq)).mp h₁
  filter_upwards [h₂] with v hv
  exact pow_eq_zero_iff two_ne_zero |>.mp hv

/-- One refinement that stays even and comes close to the law. -/
theorem refine_even (ht : 0 < t) (ha : M.Fixed t a.val) (hp : M.Classes π a.val)
    (A₀ : Messages L) (h₀ : Under A₀.ν A₀.w a.val) (F : Finset C(Msg L,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Messages L, Coarser A₀ A ∧ Under A.ν A.w a.val ∧ Even M π A ∧
      ∀ f ∈ F, |A.ν.expect (fun z => f (A.w z))-∫ u, f u ∂a.val.toMeasure| ≤ ε := by
  classical
  obtain ⟨Z,_,ν,w,g,hν,hu,hg,hf,hl⟩ := refinable a.val A₀.ν A₀.w A₀.pos h₀ F ε hε
  refine ⟨⟨Z,inferInstance,ν,w,hν⟩,⟨g,fun i l => ?_⟩,hu,fun z => ?_,hf⟩
  · refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (hg i l)
    change ν.weight z*(w z).val l*_ = _
    split_ifs <;> simp
  · change w z = blur M π (w z)
    apply Subtype.ext
    funext l
    have h := hl _ (even_almost ht ha hp l) z
    rw [← hide_linear,hide_msg] at h
    exact sub_eq_zero.mp h

/-- The prior alone. -/
def single (M : SBM L) : Messages L where
  Z := Unit
  fin := inferInstance
  ν := uniform Unit
  w _ := M.centre
  pos _ := by simp [uniform]

theorem single_under (a : M.Domain) : Under (single M).ν (single M).w a.val := by
  intro f hf
  have h := M.blind_le a.property f hf
  have h₁ : ∫ u, f u ∂M.blind.toMeasure = f M.centre := integral_dirac _ _
  rw [h₁] at h
  refine Eq.trans_le ?_ h
  exact (uniform Unit).expect_const (f M.centre)

theorem small_below {I : Type*} [Finite I] (v : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < v i → ε < v i := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 < v i → ε < v i := by
    rw [eventually_all]
    intro i
    by_cases hi : 0 < v i
    · filter_upwards [Ioo_mem_nhdsGT hi] with ε hε _
      exact hε.2
    · exact Eventually.of_forall fun _ h => absurd h hi
  obtain ⟨ε,h₁,h₂⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε,h₂,h₁⟩

theorem seeds (M : SBM L) (π : Grouping L C) : Seeds M π := by
  classical
  intro t ht a ha hp
  let q : L × L → C(Msg L,ℝ) := fun p =>
    ⟨fun u => (M.field p.1 u-M.field p.2 u)^2,((M.field_cont _).sub (M.field_cont _)).pow 2⟩
  obtain ⟨ε,hε,hlow⟩ := small_below fun p => ∫ u, q p u ∂a.val.toMeasure
  obtain ⟨A,_,hu,he,hf⟩ := refine_even ht ha hp (single M) (single_under a)
    (Finset.univ.image q) hε
  refine ⟨A,hu,he,fun c e hce => ?_⟩
  obtain ⟨x,rfl⟩ := π.property c
  obtain ⟨y,rfl⟩ := π.property e
  have h₁ : 0 < ∫ u, q (x,y) u ∂a.val.toMeasure := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h => hce ?_
    exact (hp x y).mpr ((M.same_iff x y).mpr h.symm)
  have h₂ := hf (q (x,y)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h₃ : 0 < A.ν.expect fun z => q (x,y) (A.w z) := by
    have := (abs_le.mp h₂).1
    linarith [hlow (x,y) h₁]
  by_contra! h
  have hq := M.classes_equitable π ht ha hp
  have h₄ : (A.ν.expect fun z => q (x,y) (A.w z)) = 0 := by
    refine (expect_congr _ fun z => ?_).trans (A.ν.expect_const 0)
    change (M.field x (A.w z)-M.field y (A.w z))^2 = 0
    rw [even_field hq he x z,even_field hq he y z,h z,sub_self]
    norm_num
  exact h₃.ne' h₄

theorem chains (M : SBM L) (π : Grouping L C) : Chains M π := by
  classical
  intro K t a ha hmono A₀ h₀ F ε hε
  induction K with
  | zero =>
    obtain ⟨h₁,h₂,h₃⟩ := ha 0 le_rfl
    obtain ⟨A,hc,hu,he,hf⟩ := refine_even h₁ h₂ h₃ A₀ h₀ F hε
    refine ⟨fun _ => A,hc,fun i hi => absurd hi (Nat.not_lt_zero i),fun i hi => ?_⟩
    obtain rfl := Nat.le_zero.mp hi
    exact ⟨hu,he,hf⟩
  | succ K ih =>
    obtain ⟨A,hc,hs,hA⟩ := ih (fun i hi => ha i (Nat.le_succ_of_le hi))
      fun i hi => hmono i (Nat.lt_succ_of_lt hi)
    obtain ⟨h₁,h₂,h₃⟩ := ha (K+1) le_rfl
    have hu : Under (A K).ν (A K).w (a (K+1)).val := fun f hf =>
      ((hA K le_rfl).1 f hf).trans (hmono K (Nat.lt_succ_self K) f hf)
    obtain ⟨B,hBc,hBu,hBe,hBf⟩ := refine_even h₁ h₂ h₃ (A K) hu F hε
    let A' : ℕ → Messages L := fun i => if i ≤ K then A i else B
    have e₁ {i : ℕ} (hi : i ≤ K) : A' i = A i := by simp [A',hi]
    have e₂ : A' (K+1) = B := by simp [A']
    refine ⟨A',(e₁ (Nat.zero_le K)).symm ▸ hc,fun i hi => ?_,fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [e₁ h.le,e₁ h]
        exact hs i h
      · rw [e₁ le_rfl,e₂]
        exact hBc
    · rcases Nat.le_succ_iff.mp hi with h | rfl
      · exact (e₁ h).symm ▸ hA i h
      · exact e₂.symm ▸ ⟨hBu,hBe,hBf⟩

end Route
end Visibility

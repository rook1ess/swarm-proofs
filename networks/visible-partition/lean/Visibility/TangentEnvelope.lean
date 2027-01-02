module
public import Visibility.Contact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L : Type*} [Fintype L] {μ ν : Law L}

def Joined (μ ν : Law L) (z y : Msg L) := ∀ p : FlatTest μ ν, p.T z y = p.f y

def FlatTest.scale (p : FlatTest μ ν) (r : ℝ) (hr : 0 ≤ r) : FlatTest μ ν where
  f y := r * p.f y
  T z y := r * p.T z y
  cont := continuous_const.mul p.cont
  lin z := by
    obtain ⟨c,hc⟩ := p.lin z
    refine ⟨fun i => r*c i,?_⟩
    funext y
    simp only [hc,linearTest,Finset.mul_sum,mul_assoc]
  touch z := by rw [p.touch]
  bound z y := mul_le_mul_of_nonneg_left (p.bound z y) hr
  eq := by rw [integral_const_mul,integral_const_mul,p.eq]

theorem finite_penalty {g : Msg L → ℝ} {A : Msg L → Msg L → ℝ}
    (hg : Continuous g) (hc : Continuous (Function.uncurry A))
    (hj : ∀ z y, Joined μ ν z y → g y = A z y) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : FlatTest μ ν, ∀ z y, g y - A z y ≤ ε + (p.f y - p.T z y) := by
  let U := fun p : FlatTest μ ν => {w : Msg L × Msg L |
    g w.2 - A w.1 w.2 < ε + (p.f w.2 - p.T w.1 w.2)}
  have ho (p) : IsOpen (U p) := isOpen_lt ((hg.comp continuous_snd).sub hc)
    (continuous_const.add (((FlatTest.continuous p).comp continuous_snd).sub p.cont))
  have hu : Set.univ ⊆ ⋃ p, U p := by
    rintro ⟨z,y⟩ _
    apply Set.mem_iUnion.mpr
    by_cases h : Joined μ ν z y
    · refine ⟨FlatTest.total (∅ : Finset (FlatTest μ ν)) id,?_⟩
      simpa [U,FlatTest.total,hj z y h] using hε
    unfold Joined at h
    push Not at h
    obtain ⟨p,hp⟩ := h
    have hd := sub_pos.mpr (lt_of_le_of_ne (p.bound z y) hp)
    let r := |g y - A z y| / (p.f y - p.T z y)
    refine ⟨p.scale r (by unfold r; positivity),?_⟩
    change g y - A z y < ε + (r * p.f y - r * p.T z y)
    rw [← mul_sub,show r * (p.f y - p.T z y) = _ from div_mul_cancel₀ _ hd.ne']
    linarith [le_abs_self (g y - A z y)]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨FlatTest.total s id,fun z y => ?_⟩
  obtain ⟨p,hp,hp'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (z,y)))
  apply le_trans (le_of_lt (show g y - A z y < ε + (p.f y - p.T z y) from hp'))
  apply add_le_add le_rfl
  change _ ≤ (∑ p ∈ s, p.f y) - ∑ p ∈ s, p.T z y
  rw [← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun p : FlatTest μ ν => p.f y - p.T z y)
    (fun p _ => sub_nonneg.mpr (p.bound z y)) hp

theorem supported_envelope [Nonempty L] (A : Msg L → Msg L → ℝ)
    (hc : Continuous (Function.uncurry A)) (hl : ∀ z, ∃ c, A z = linearTest c) :
    ∃ F, Supported F ∧ (∀ y, A y y ≤ F y) ∧ (∀ y, ∃ z, A z y = F y) := by
  have ne : (Set.univ : Set (Msg L)).Nonempty := by
    classical
    let i : L := Classical.arbitrary L
    exact ⟨⟨fun a => if a = i then 1 else 0,by intro a; by_cases h : a = i <;> simp [h],by simp⟩,trivial⟩
  let F := fun y => sSup ((fun z => A z y) '' Set.univ)
  have ht (y) : Continuous (fun z => A z y) := hc.comp (continuous_id.prodMk continuous_const)
  have he (y) : ∃ z, A z y = F y := by
    obtain ⟨z,_,hz⟩ := (isCompact_univ.image (ht y)).sSup_mem (ne.image _)
    exact ⟨z,hz⟩
  have hle (z y) : A z y ≤ F y := le_csSup (isCompact_univ.image
    (ht y)).bddAbove ⟨z,Set.mem_univ _,rfl⟩
  refine ⟨F,⟨isCompact_univ.continuous_sSup (f := fun y z => A z y)
    (hc.comp continuous_swap),fun y => ?_⟩,fun y => hle y y,he⟩
  obtain ⟨z,hz⟩ := he y
  obtain ⟨c,he'⟩ := hl z
  exact ⟨c,he' ▸ hz,fun x => by rw [← he']; exact hle z x⟩

theorem joined_le [Nonempty L] (h : Astra.Refines μ ν)
    {g : Msg L → ℝ} {A : Msg L → Msg L → ℝ}
    (hg : Continuous g) (hc : Continuous (Function.uncurry A)) (hl : ∀ z, ∃ c, A z = linearTest c)
    (hd : ∀ y, g y = A y y) (hj : ∀ z y, Joined μ ν z y → g y = A z y) :
    ∫ y, g y ∂ν.toMeasure ≤ ∫ y, g y ∂μ.toMeasure := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp⟩ := finite_penalty hg hc hj hε
  have lin (z) : ∃ c, (fun y => p.T z y - A z y) = linearTest c := by
    obtain ⟨a,ha⟩ := p.lin z
    obtain ⟨b,hb⟩ := hl z
    exact ⟨fun i => a i - b i,by funext y; rw [ha,hb,linear_diff]⟩
  obtain ⟨F,hf,h₁,h₂⟩ := supported_envelope _ (p.cont.sub hc) lin
  have hlow : ∫ y, p.f y - g y ∂μ.toMeasure ≤ ∫ y, F y ∂μ.toMeasure := by
    apply integral_mono (compact_int (p.continuous.sub hg)) (compact_int hf.1)
    intro y
    simpa only [p.touch,hd,Pi.sub_apply] using h₁ y
  have hhigh : ∫ y, F y ∂ν.toMeasure ≤ ∫ y, p.f y - g y + ε ∂ν.toMeasure := by
    apply integral_mono (compact_int hf.1) (compact_int ((p.continuous.sub hg).add continuous_const))
    intro y
    obtain ⟨z,hz⟩ := h₂ y
    change p.T z y - A z y = F y at hz
    change F y ≤ p.f y - g y + ε
    linarith [hp z y]
  rw [integral_sub (compact_int p.continuous) (compact_int hg),p.eq] at hlow
  have hi : Integrable (fun y => p.f y - g y) ν.toMeasure := compact_int (p.continuous.sub hg)
  rw [integral_add hi (integrable_const _),
    integral_sub (compact_int p.continuous) (compact_int hg)] at hhigh
  simp only [integral_const,probReal_univ,one_smul] at hhigh
  linarith [h _ hf]

theorem joined_eq [Nonempty L] (h : Astra.Refines μ ν)
    {g : Msg L → ℝ} {A : Msg L → Msg L → ℝ}
    (hg : Continuous g) (hc : Continuous (Function.uncurry A)) (hl : ∀ z, ∃ c, A z = linearTest c)
    (hd : ∀ y, g y = A y y) (hj : ∀ z y, Joined μ ν z y → g y = A z y) :
    ∫ y, g y ∂μ.toMeasure = ∫ y, g y ∂ν.toMeasure := by
  apply le_antisymm _ (joined_le h hg hc hl hd hj)
  have lin (z) : ∃ c, (fun y => -A z y) = linearTest c := by
    obtain ⟨a,ha⟩ := hl z
    refine ⟨fun i => -a i,?_⟩
    funext y
    simp [ha,linearTest]
  have he := joined_le (A := fun z y => -A z y) h hg.neg hc.neg lin
    (fun y => congrArg Neg.neg (hd y)) (fun z y ht => congrArg Neg.neg (hj z y ht))
  simpa only [Pi.neg_apply,integral_neg,neg_le_neg_iff] using he

end Visibility

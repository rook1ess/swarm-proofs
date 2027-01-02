module
public import Visibility.TailsCouple

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A finite law of messages below `a` has a finite refinement that is still below
`a` and as close to it as one likes: couple, cut the messages into small cells and
take the conditional means. -/

set_option linter.unusedSectionVars false

namespace Marks
open MeasureTheory Real
universe u
variable {L : Type u} [Fintype L]

section cells
variable {X J : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] (p : ProbabilityMeasure X) {q : X → J} (hq : Measurable q)

/-- The integral over one cell. -/
def part (p : ProbabilityMeasure X) (q : X → J) (j : J) (f : X → ℝ) : ℝ :=
  ∫ x, (if q x = j then f x else 0) ∂(p : Measure X)

include hq in
theorem part_int {f : X → ℝ} (hf : Continuous f) (j : J) :
    Integrable (fun x => if q x = j then f x else 0) (p : Measure X) := by
  have h := (compact_int (μ := (p : Measure X)) hf).indicator (hq (measurableSet_singleton j))
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : q x = j <;> simp [Set.indicator,hx]

include hq in
theorem part_sum {f : X → ℝ} (hf : Continuous f) : ∑ j, part p q j f = ∫ x, f x ∂(p : Measure X) := by
  unfold part
  rw [← integral_finsetSum _ fun j _ => part_int p hq hf j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

include hq in
theorem part_mono {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {j : J}
    (h : ∀ x, q x = j → f x ≤ g x) : part p q j f ≤ part p q j g := by
  refine integral_mono (part_int p hq hf j) (part_int p hq hg j) fun x => ?_
  dsimp only
  split
  · rename_i hx
    exact h x hx
  · exact le_rfl

theorem part_const (c : ℝ) (j : J) : part p q j (fun _ => c) = c*part p q j fun _ => 1 := by
  unfold part
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  split <;> simp

include hq in
theorem part_mass (j : J) : 0 ≤ part p q j fun _ => 1 := by
  have h := part_mono p hq (f := fun _ => 0) (g := fun _ => 1) continuous_const continuous_const
    (j := j) fun _ _ => zero_le_one
  rwa [part_const,zero_mul] at h

include hq in
theorem part_zero {f : X → ℝ} (hf : Continuous f) {j : J} (h : part p q j (fun _ => 1) = 0) :
    part p q j f = 0 := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn hf.continuousOn
  have h₁ := part_mono p hq (f := f) (g := fun _ => C) hf continuous_const (j := j)
    fun x _ => (abs_le.mp (hC x (Set.mem_univ x))).2
  have h₂ := part_mono p hq (f := fun _ => -C) (g := f) continuous_const hf (j := j)
    fun x _ => (abs_le.mp (hC x (Set.mem_univ x))).1
  rw [part_const,h,mul_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end cells

theorem sum_shown {J : Type*} [Fintype J] {m h : J → ℝ} (hm : ∀ j, 0 ≤ m j)
    (h₀ : ∀ j, m j = 0 → h j = 0) [Fintype {j // 0 < m j}] :
    ∑ j : {j // 0 < m j}, h j = ∑ j, h j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => 0 < m j) (by simp) h]
  apply Finset.sum_filter_of_ne
  intro j _ hj
  exact (hm j).lt_of_ne fun he => hj (h₀ j he.symm)

/-- Messages can be cut into finitely many small cells. -/
theorem small_cells (L : Type u) [Fintype L] [Nonempty (Msg L)] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → Msg L) (σ : Msg L → Fin m), Measurable σ ∧
      ∀ v, dist v (c (σ v)) ≤ δ := by
  obtain ⟨t,_,ht⟩ := (isCompact_univ (X := Msg L)).finite_cover_balls hδ
  obtain ⟨hf,hc⟩ := ht
  let s := hf.toFinset
  let e := s.equivFin
  let c : Fin s.card → Msg L := fun k => (e.symm k).val
  have hcov (v : Msg L) : ∃ k, dist v (c k) < δ := by
    obtain ⟨x,hx,hv⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ v))
    refine ⟨e ⟨x,hf.mem_toFinset.mpr hx⟩,?_⟩
    change dist v (e.symm (e ⟨x,_⟩)).val < δ
    rw [e.symm_apply_apply]
    exact hv
  have hne : (Finset.univ : Finset (Fin s.card)).Nonempty := by
    obtain ⟨k,_⟩ := hcov (Classical.arbitrary _)
    exact ⟨k,Finset.mem_univ k⟩
  obtain ⟨σ,F,hσ,_,he,hl⟩ := largest (fun k v => -dist v (c k))
    (fun k => (continuous_id.dist continuous_const).neg) Finset.univ hne
  refine ⟨s.card,c,σ,hσ,fun v => ?_⟩
  obtain ⟨k,hk⟩ := hcov v
  have h₁ := hl v k (Finset.mem_univ k)
  rw [he] at h₁
  linarith

theorem refinable (a : Law L) : Refinable a := by
  classical
  intro I _ _ μ w _ hu F ε hε
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  let _ : MeasurableSpace I := ⊤
  have _ : DiscreteMeasurableSpace I := ⟨fun _ => trivial⟩
  obtain ⟨p,hp,hpm⟩ := exists_joint a μ w hu
  have : Nonempty (Msg L) := by
    have h := a.nonempty
    exact h
  -- a modulus of continuity for all the functions
  obtain ⟨δ,hδ,hF⟩ : ∃ δ > 0, ∀ f ∈ F, ∀ u v : Msg L, dist u v ≤ δ → |f u-f v| ≤ ε/2 := by
    have h (f : C(Msg L,ℝ)) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u v : Msg L, dist u v ≤ δ → |f u-f v| ≤ ε/2 := by
      obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr u v huv
      exact (h (huv.trans_lt hr.2)).le
    have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ f ∈ F, ∀ u v : Msg L, dist u v ≤ δ → |f u-f v| ≤ ε/2 :=
      (Filter.eventually_all_finset F).mpr fun f _ => h f
    obtain ⟨δ,h₂,h₃⟩ := (h₁.and self_mem_nhdsWithin).exists
    exact ⟨δ,h₃,h₂⟩
  obtain ⟨n,c,σ,hσ,hc⟩ := small_cells L hδ
  let q : Msg L × I → Fin n × I := fun x => (σ x.1,x.2)
  have hq : Measurable q := (hσ.comp measurable_fst).prodMk measurable_snd
  let m := fun z => part p q z fun _ => 1
  have hm (z) : 0 ≤ m z := part_mass p hq z
  let y := fun (z : Fin n × I) (l : L) => part p q z fun x => x.1.val l
  have hcl (l : L) : Continuous fun x : Msg L × I => x.1.val l :=
    (coord_cont l).comp continuous_fst
  have hlin (e : L → ℝ) (z) : ∑ l, e l*y z l = part p q z fun x => linearTest e x.1 := by
    unfold y part
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun l _ => (part_int p hq (hcl l) z).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    split
    · rfl
    · simp
  have hy₁ (z) : ∑ l, y z l = m z := by
    have h := hlin (fun _ => 1) z
    simp only [one_mul,linear_const] at h
    exact h
  have hy₀ (z) (l) : 0 ≤ y z l := by
    have h := part_mono p hq (f := fun _ => 0) (g := fun x => x.1.val l) continuous_const (hcl l)
      (j := z) fun x _ => x.1.property.1 l
    rwa [part_const,zero_mul] at h
  let Z := {z : Fin n × I // 0 < m z}
  let v : Z → Msg L := fun z => ⟨fun l => y z.val l/m z.val,
    fun l => div_nonneg (hy₀ _ _) z.property.le,by
      rw [← Finset.sum_div,hy₁,div_self z.property.ne']⟩
  have hv (z : Z) (e : L → ℝ) : m z.val*linearTest e (v z) =
      part p q z.val fun x => linearTest e x.1 := by
    rw [← hlin,linearTest,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change m z.val*(e l*(y z.val l/m z.val)) = _
    have := z.property.ne'
    field_simp
  have hfst {f : Msg L → ℝ} (hf : Continuous f) :
      ∫ x, f x.1 ∂(p : Measure (Msg L × I)) = ∫ u, f u ∂a.toMeasure := hp ⟨f,hf⟩
  have hcf {f : Msg L → ℝ} (hf : Continuous f) : Continuous fun x : Msg L × I => f x.1 :=
    hf.comp continuous_fst
  have total {f : Msg L → ℝ} (hf : Continuous f) :
      ∑ z : Z, part p q z.val (fun x => f x.1) = ∫ u, f u ∂a.toMeasure := by
    rw [← hfst hf,← part_sum p hq (hcf hf)]
    exact sum_shown hm fun z hz => part_zero p hq (hcf hf) hz
  have h₁ : ∑ z : Z, m z.val = 1 := by
    have h := total (f := fun _ => 1) continuous_const
    simpa using h
  let ν : FiniteLaw Z := ⟨fun z => m z.val,fun z => z.property.le,h₁⟩
  refine ⟨Z,inferInstance,ν,v,fun z => z.val.2,fun z => z.property,?_,?_,?_,?_⟩
  · intro f hf
    rw [← total hf.1]
    refine Finset.sum_le_sum fun z _ => ?_
    obtain ⟨e,he,hl⟩ := hf.2 (v z)
    change m z.val*f (v z) ≤ _
    rw [← he,hv]
    exact part_mono p hq (hcf (linear_cont e)) (hcf hf.1) fun x _ => hl x.1
  · intro i l
    have e₁ (z : Z) : (if z.val.2 = i then ν.weight z*(v z).val l else 0) =
        if z.val.2 = i then y z.val l else 0 := by
      congr 1
      change m z.val*(y z.val l/m z.val) = _
      exact mul_div_cancel₀ _ z.property.ne'
    simp only [e₁]
    rw [sum_shown hm (h := fun z => if z.2 = i then y z l else 0) (fun z hz => by
      rw [show y z l = 0 from part_zero p hq (hcl l) hz]; simp)]
    rw [← hpm i l]
    have e₂ (z : Fin n × I) : (if z.2 = i then y z l else 0) = part p q z (slot i l) := by
      unfold y part
      split
      · rename_i hz
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        split
        · rename_i hx
          have : x.2 = i := by rw [← hz,← hx]
          simp [slot,this]
        · rfl
      · rename_i hz
        symm
        apply integral_eq_zero_of_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        split
        · rename_i hx
          have : x.2 ≠ i := by rw [show x.2 = z.2 by rw [← hx]]; exact hz
          simp [slot,this]
        · rfl
    simp only [e₂]
    exact part_sum p hq (slot i l).continuous
  · intro f hf
    have hcell (z : Z) : |f (v z)-f (c z.val.1)| ≤ ε/2 := by
      apply hF f hf
      rw [Subtype.dist_eq,dist_pi_le_iff hδ.le]
      intro l
      rw [Real.dist_eq]
      have hz := z.property
      have b (x : Msg L × I) (hx : q x = z.val) : |x.1.val l-(c z.val.1).val l| ≤ δ := by
        have h₂ := hc x.1
        have h₃ : σ x.1 = z.val.1 := by rw [← hx]
        rw [h₃,Subtype.dist_eq,dist_pi_le_iff hδ.le] at h₂
        have h₄ := h₂ l
        rwa [Real.dist_eq] at h₄
      have h₂ := part_mono p hq (f := fun x => x.1.val l) (g := fun _ => (c z.val.1).val l+δ)
        (hcl l) continuous_const fun x hx => by linarith [(abs_le.mp (b x hx)).2]
      have h₃ := part_mono p hq (f := fun _ => (c z.val.1).val l-δ) (g := fun x => x.1.val l)
        continuous_const (hcl l) fun x hx => by linarith [(abs_le.mp (b x hx)).1]
      rw [part_const] at h₂ h₃
      have h₄ : (v z).val l = y z.val l/m z.val := rfl
      rw [h₄,abs_le]
      constructor
      · have : (c z.val.1).val l-δ ≤ y z.val l/m z.val := (le_div_iff₀ hz).mpr h₃
        linarith
      · have : y z.val l/m z.val ≤ (c z.val.1).val l+δ := (div_le_iff₀ hz).mpr h₂
        linarith
    have near (z : Z) (x : Msg L × I) (hx : q x = z.val) : |f x.1-f (v z)| ≤ ε := by
      have h₂ := hF f hf x.1 (c z.val.1) (by
        have h₃ := hc x.1
        rwa [show σ x.1 = z.val.1 by rw [← hx]] at h₃)
      have h₃ := hcell z
      have h₄ := abs_sub_le (f x.1) (f (c z.val.1)) (f (v z))
      rw [abs_sub_comm (f (c z.val.1))] at h₄
      linarith
    have up (z : Z) : part p q z.val (fun x => f x.1) ≤ (f (v z)+ε)*m z.val := by
      have h₂ := part_mono p hq (f := fun x => f x.1) (g := fun _ => f (v z)+ε)
        (hcf f.continuous) continuous_const fun x hx => by linarith [(abs_le.mp (near z x hx)).2]
      rwa [part_const] at h₂
    have low (z : Z) : (f (v z)-ε)*m z.val ≤ part p q z.val (fun x => f x.1) := by
      have h₂ := part_mono p hq (f := fun _ => f (v z)-ε) (g := fun x => f x.1)
        continuous_const (hcf f.continuous) fun x hx => by linarith [(abs_le.mp (near z x hx)).1]
      rwa [part_const] at h₂
    have s₁ := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => up z
    have s₂ := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => low z
    rw [total f.continuous] at s₁ s₂
    have e₁ : ∑ z : Z, (f (v z)+ε)*m z.val = ν.expect (fun z => f (v z))+ε := by
      simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,h₁,mul_one]
      congr 1
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    have e₂ : ∑ z : Z, (f (v z)-ε)*m z.val = ν.expect (fun z => f (v z))-ε := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,mul_one]
      congr 1
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [e₁] at s₁
    rw [e₂] at s₂
    rw [abs_le]
    constructor <;> linarith
  · intro e he z
    have hz : Continuous fun u : Msg L => |linearTest e u| := (linear_cont e).abs
    have h₂ : ∫ u, |linearTest e u| ∂a.toMeasure = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with u hu'
      simp [hu']
    have h₃ : part p q z.val (fun x => |linearTest e x.1|) ≤ 0 := by
      refine (Finset.single_le_sum (f := fun z : Z => part p q z.val fun x => |linearTest e x.1|)
        (fun j _ => ?_) (Finset.mem_univ z)).trans ((total hz).trans h₂).le
      have h₄ := part_mono p hq (f := fun _ => 0) (g := fun x => |linearTest e x.1|)
        continuous_const (hcf hz) (j := j.val) fun x _ => abs_nonneg _
      rwa [part_const,zero_mul] at h₄
    have h₄ := part_mono p hq (f := fun x => linearTest e x.1) (g := fun x => |linearTest e x.1|)
      (hcf (linear_cont e)) (hcf hz) (j := z.val) fun x _ => le_abs_self _
    have h₅ := part_mono p hq (f := fun x => linearTest (fun l => -e l) x.1)
      (g := fun x => |linearTest e x.1|) (hcf (linear_cont _)) (hcf hz) (j := z.val) fun x _ => by
        have : linearTest (fun l => -e l) x.1 = -linearTest e x.1 := by simp [linearTest]
        rw [this]
        exact neg_le_abs _
    rw [← hv] at h₄ h₅
    have h₆ : linearTest (fun l => -e l) (v z) = -linearTest e (v z) := by simp [linearTest]
    rw [h₆] at h₅
    have hp' := z.property
    apply le_antisymm
    · exact nonpos_of_mul_nonpos_right (h₄.trans h₃) hp'
    · have := nonpos_of_mul_nonpos_right (h₅.trans h₃) hp'
      linarith

end Marks
end Visibility

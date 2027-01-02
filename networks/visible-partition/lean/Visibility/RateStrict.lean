module
public import Visibility.RateSingle
public import Visibility.CubicKL

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The mean cost of the clock marks is strictly increasing in the order of the laws. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Leaf Walk
universe u
variable {L : Type u} [Fintype L] {d b : ℝ} {g : L → ℝ}

theorem lam_expansion (hg : ∀ u : Msg L, 0 < linearTest g u) (z : Msg L) :
    ∃ c : L → ℝ, ∀ u, lam g u = linearTest c u+
      intensityKL (linearTest g u) (linearTest g z) := by
  let y := linearTest g z
  refine ⟨fun a => log y*g a+(Λ y-log y*y),fun u => ?_⟩
  rw [linear_combo]
  have hx := hg u
  have hy : 0 < y := hg z
  change Λ (linearTest g u) = log y*linearTest g u+(Λ y-log y*y)+
    intensityKL (linearTest g u) y
  unfold Λ intensityKL
  ring

theorem weighted_linear {I : Type*} (s : Finset I) (w : I → ℝ) (c : I → L → ℝ) (u : Msg L) :
    linearTest (fun a => ∑ i ∈ s, w i*c i a) u = ∑ i ∈ s, w i*linearTest (c i) u := by
  unfold linearTest
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem linear_lipschitz (hg : ReplicaMetric.Box d b g) (hd : 0 < d) (u z : Msg L) :
    (linearTest g u-linearTest g z)^2 ≤
      Fintype.card L*b^2*∑ a, (u.val a-z.val a)^2 := by
  have h : linearTest g u-linearTest g z = ∑ a, g a*(u.val a-z.val a) := by
    unfold linearTest
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (fun a => u.val a-z.val a)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _a : L, b^2 := Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (hd.le.trans (hg a).1) (hg a).2 2
    _ = _ := by simp

variable [DecidableEq L] [Nonempty L]

def strictness (L : Type*) [Fintype L] (d b : ℝ) := d/(48*(Fintype.card L:ℝ)^2*b^2)

/-- A small multiple of any probe can be subtracted from the cost of the noisy label. -/
theorem noisy_support (hd : 0 < d) (hb : 0 < b) (hg : ReplicaMetric.Box d b g) :
    Supported (fun u => (noisy (L := L)).cost u-strictness L d b*Λ (linearTest g u)) := by
  let q := (Fintype.card L:ℝ)
  have hq : (1:ℝ) ≤ q := by unfold q;exact_mod_cast Fintype.card_pos (α := L)
  have hq₀ : 0 < q := by linarith
  let c₀ := q/(q+1)
  have hc₀ : 1/2 ≤ c₀ := by
    unfold c₀
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hc₁ : c₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hl (y a : L) : likelihood (noisy (L := L)) y a = c₀*(1+if a=y then 1 else 0) := by
    change (q+1)⁻¹*(1+if a=y then 1 else 0)/q⁻¹ = _
    unfold c₀
    field_simp
  have hlin (y : L) (u : Msg L) : linearTest (likelihood (noisy (L := L)) y) u = c₀*(1+u.val y) := by
    unfold linearTest
    simp only [hl,mul_assoc,← Finset.mul_sum,add_mul,one_mul,Finset.sum_add_distrib,ite_mul,
      zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [u.property.2]
  have hun (y : L) (u : Msg L) : 0 ≤ u.val y ∧ u.val y ≤ 1 := by
    refine ⟨u.property.1 y,?_⟩
    calc
      _ ≤ ∑ a, u.val a := Finset.single_le_sum (fun a _ => u.property.1 a) (Finset.mem_univ y)
      _ = 1 := u.property.2
  have hpos (y : L) (u : Msg L) : 0 < linearTest (likelihood (noisy (L := L)) y) u := by
    rw [hlin]
    have := (hun y u).1
    positivity
  have hcost (u : Msg L) : (noisy (L := L)).cost u =
      ∑ y, q⁻¹*lam (likelihood (noisy (L := L)) y) u := by
    have h := congrArg (fun f : C(Msg L,ℝ) => f u) (tuned_cost (noisy (L := L)))
    rw [ContinuousMap.sum_apply] at h
    exact h
  have hgp (u : Msg L) : 0 < linearTest g u := hd.trans_le (linear_range hg u).1
  constructor
  · exact (noisy (L := L)).cost_cont.sub (continuous_const.mul (lam g).continuous)
  intro z
  choose c hc using fun y => lam_expansion (hpos y) z
  obtain ⟨e,he⟩ := lam_expansion hgp z
  let ε := strictness L d b
  have hform (u : Msg L) : (noisy (L := L)).cost u-ε*Λ (linearTest g u) =
      linearTest (fun a => 1*(∑ y, q⁻¹*c y a)+(-ε)*e a) u+
      ((∑ y, q⁻¹*intensityKL (linearTest (likelihood (noisy (L := L)) y) u)
        (linearTest (likelihood (noisy (L := L)) y) z))-
          ε*intensityKL (linearTest g u) (linearTest g z)) := by
    have h₁ : linearTest (fun a => 1*(∑ y, q⁻¹*c y a)+(-ε)*e a) u =
        (∑ y, q⁻¹*linearTest (c y) u)-ε*linearTest e u := by
      have h₂ := weighted_linear Finset.univ (fun _ : L => q⁻¹) c u
      unfold linearTest at h₂ ⊢
      simp only [add_mul,one_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at h₂ ⊢
      rw [h₂]
      ring
    have h₃ : Λ (linearTest g u) = linearTest e u+intensityKL (linearTest g u) (linearTest g z) :=
      he u
    rw [h₁,hcost,h₃]
    simp only [hc,mul_add,Finset.sum_add_distrib]
    ring
  have hzero {x : ℝ} (_ : 0 < x) : intensityKL x x = 0 := by
    unfold intensityKL
    ring
  refine ⟨fun a => 1*(∑ y, q⁻¹*c y a)+(-ε)*e a,?_,fun u => ?_⟩
  · have h := hform z
    simp only [hzero (hpos _ z),hzero (hgp z),mul_zero,Finset.sum_const_zero,sub_zero,
      add_zero] at h
    exact h.symm
  · change _ ≤ (noisy (L := L)).cost u-ε*Λ (linearTest g u)
    rw [hform u]
    apply le_add_of_nonneg_right
    rw [sub_nonneg]
    let S := ∑ a, (u.val a-z.val a)^2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₁ : intensityKL (linearTest g u) (linearTest g z) ≤ q*b^2*S/d := by
      apply (KL_upper (hgp u) (hgp z)).trans
      exact div_le_div₀ (by positivity) (linear_lipschitz hg hd u z) hd (linear_range hg z).1
    have h₂ : S/(48*q) ≤ ∑ y, q⁻¹*intensityKL (linearTest (likelihood (noisy (L := L)) y) u)
        (linearTest (likelihood (noisy (L := L)) y) z) := by
      unfold S
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro y _
      have h₃ := KL_quadratic (b := 2) (hpos y u) (hpos y z)
        (by rw [hlin];nlinarith [(hun y u).1,(hun y u).2])
        (by rw [hlin];nlinarith [(hun y z).1,(hun y z).2])
      rw [hlin,hlin] at h₃ ⊢
      have h₄ : (c₀*(1+u.val y)-c₀*(1+z.val y))^2 = c₀^2*(u.val y-z.val y)^2 := by ring
      rw [h₄] at h₃
      have h₅ : 1/4*(u.val y-z.val y)^2 ≤ c₀^2*(u.val y-z.val y)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h₆ : (u.val y-z.val y)^2/48 ≤ intensityKL (c₀*(1+u.val y)) (c₀*(1+z.val y)) := by
        linarith
      calc
        _ = q⁻¹*((u.val y-z.val y)^2/48) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)
    have hε : 0 ≤ ε := by unfold ε strictness;positivity
    calc
      _ ≤ ε*(q*b^2*S/d) := mul_le_mul_of_nonneg_left h₁ hε
      _ = S/(48*q) := by
        unfold ε strictness
        change d/(48*q^2*b^2)*(q*b^2*S/d) = _
        field_simp
      _ ≤ _ := h₂

omit [DecidableEq L] [Nonempty L] in
theorem lam_supported (hd : 0 < d) (hg : ReplicaMetric.Box d b g) : Supported (lam g) := by
  have hgp (u : Msg L) : 0 < linearTest g u := hd.trans_le (linear_range hg u).1
  refine ⟨(lam g).continuous,fun z => ?_⟩
  obtain ⟨c,hc⟩ := lam_expansion hgp z
  refine ⟨c,?_,fun u => ?_⟩
  · rw [hc z]
    unfold intensityKL
    ring
  · rw [hc u]
    exact le_add_of_nonneg_right (KL_nonneg (hgp u) (hgp z))

/-- Ordered laws with the same mean cost of the noisy label coincide. -/
theorem noisy_strict {M : SBM L} {x y : M.Domain} (h : Astra.Refines x.val y.val)
    (he : (noisy (L := L)).average y.val ≤ (noisy (L := L)).average x.val) : x = y := by
  have hd : (0:ℝ) < 1/2 := by norm_num
  have hb : (1/2:ℝ) < 2 := by norm_num
  apply Subtype.ext
  apply readout_identifies M hd x.property y.property hb
  intro g hg
  apply le_antisymm (h _ (lam_supported hd hg))
  have hs := h _ (noisy_support hd (by norm_num) hg)
  have hi (μ : Law L) : ∫ u, ((noisy (L := L)).cost u-strictness L (1/2) 2*Λ (linearTest g u))
      ∂μ.toMeasure = (noisy (L := L)).average μ-strictness L (1/2) 2*readout μ g := by
    have hc : Continuous fun u : Msg L => Λ (linearTest g u) := (lam g).continuous
    rw [integral_sub (compact_int (noisy (L := L)).cost_cont)
      ((compact_int hc).const_mul _),integral_const_mul]
    rfl
  rw [hi,hi] at hs
  have hε : 0 < strictness L (1/2) 2 := by
    have : 0 < (Fintype.card L:ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
    unfold strictness
    positivity
  by_contra! hc
  change readout x.val g < readout y.val g at hc
  nlinarith

omit [DecidableEq L] [Nonempty L] in
theorem average_mono {Z : Type*} [Fintype Z] (H : Side L Z) (hd : 0 < d)
    (hH : Tuned d b H) {μ ν : Law L} (h : Astra.Refines μ ν) : H.average μ ≤ H.average ν := by
  have he (ρ : Law L) : H.average ρ = ∑ y, H.base.weight y*readout ρ (likelihood H y) := by
    change Star.eval (costTest H) ρ = _
    rw [tuned_cost]
    change ∫ u, (∑ y, H.base.weight y • lam (likelihood H y)) u ∂ρ.toMeasure = _
    simp only [ContinuousMap.sum_apply]
    rw [integral_finsetSum _ fun y _ => compact_int (H.base.weight y • lam (likelihood H y)).continuous]
    apply Finset.sum_congr rfl
    intro y _
    change ∫ u, H.base.weight y*lam (likelihood H y) u ∂ρ.toMeasure = _
    rw [integral_const_mul]
    rfl
  rw [he,he]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h _ (lam_supported hd (hH y))) (H.full y).le

variable {I : Type u} [Fintype I] {R : I → Side L Bool}

theorem clock_split (R : I → Side L Bool) (μ : Law L) : (simultaneous R).average μ =
    (uniform (Option I)).expect fun i =>
      4⁻¹*(family R i).average μ+4⁻¹*(noisy (L := L)).average μ := by
  have hc (u : Msg L) : (simultaneous R).cost u = (uniform (Option I)).expect fun i =>
      4⁻¹*(family R i).cost u+4⁻¹*(noisy (L := L)).cost u := by
    let Q : FiniteLaw L := ⟨u.val,u.property.1,u.property.2⟩
    have h (i) : (boost (family R i)).info Q =
        4⁻¹*(family R i).info Q+4⁻¹*(noisy (L := L)).info Q := by
      simp only [boost,fair_info,empty_information]
      ring
    have h₁ : (simultaneous R).info Q = (uniform (Option I)).expect fun i =>
        (boost (family R i)).info Q := mixture_info _ (uniform_weight (Option I)) _
    simp only [h] at h₁
    rw [(simultaneous R).coord_info u] at h₁
    rw [h₁]
    apply expect_congr
    intro i
    rw [(family R i).coord_info u,(noisy (L := L)).coord_info u]
  have he : costTest (simultaneous R) = ∑ i, (uniform (Option I)).weight i •
      ((4⁻¹:ℝ) • costTest (family R i)+(4⁻¹:ℝ) • costTest (noisy (L := L))) := by
    ext u
    rw [ContinuousMap.sum_apply]
    exact hc u
  change action μ (costTest (simultaneous R)) = _
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_add,map_smul,map_smul]
  rfl

/-- Ordered laws with the same mean cost of the clock marks coincide. -/
theorem clock_strict {M : SBM L} (hd : 0 < d) (hd' : d ≤ 1) (hb : 1 ≤ b)
    (hR : ∀ i, Tuned d b (R i)) {x y : M.Domain} (h : Astra.Refines x.val y.val)
    (he : (simultaneous R).average y.val ≤ (simultaneous R).average x.val) : x = y := by
  apply noisy_strict h
  by_contra! hc
  have hF (i) : Tuned d b (family R i) := by
    cases i with
    | none => exact tuned_silent hd' hb
    | some i => exact hR i
  rw [clock_split,clock_split] at he
  have hs : (uniform (Option I)).expect (fun i =>
      4⁻¹*(family R i).average x.val+4⁻¹*(noisy (L := L)).average y.val) ≤
      (uniform (Option I)).expect fun i =>
        4⁻¹*(family R i).average y.val+4⁻¹*(noisy (L := L)).average y.val :=
    expect_mono _ fun i => by linarith [average_mono (family R i) hd (hF i) h]
  simp only [expect_add,expect_const] at he hs
  linarith

end Rate
end Visibility

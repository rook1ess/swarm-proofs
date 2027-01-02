module
public import Visibility.TailsMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A handful of marks shows at most what the Poisson marks show. The relation
`Side.Below` is closed under independent channels and under more marks. -/

set_option linter.unusedSectionVars false

universe u v w

namespace SBM
open MeasureTheory Real
open scoped SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

theorem psi_mono (ht : 0 ≤ t) {x y : M.Domain} (h : x ≤ y) : M.psi t x.val ≤ M.psi t y.val := by
  have h₁ := M.psi_support ht x.property y.property (.inl h)
  have h₂ : M.coupling (M.updateLaw ht x.property) x.val ≤
      M.coupling (M.updateLaw ht x.property) y.val := M.pair_mono' (M.iterateBP ht x) h
  have h₃ := mul_nonneg ht (sub_nonneg.mpr h₂)
  linarith

theorem blend_left (r : Portion) {a b : M.Domain} (h : a ≤ b) (x : M.Domain) :
    M.blend r a x ≤ M.blend r b x := by
  apply M.pool_mono
  intro i
  cases i
  · exact h
  · exact le_rfl

theorem blend_twice {r r' s : Portion} (h : r'.val*r.val = s.val) (a x : M.Domain) :
    M.blend r' a (M.blend r a x) = M.blend s a x := by
  apply Subtype.ext
  apply Star.ext_law
  intro f
  have h₁ := M.blend_eval r' a (M.blend r a x) f.continuous
  have h₂ := M.blend_eval r a x f.continuous
  have h₃ := M.blend_eval s a x f.continuous
  unfold Star.eval
  rw [h₁,h₂,h₃,← h]
  ring

theorem entropy_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1-y+log y*x ≤ Λ x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at h
  unfold Λ
  linarith

end SBM

namespace Side
open MeasureTheory Real
open scoped SBM
variable {L : Type u} [Fintype L] {Y : Type v} {Z : Type w} [Fintype Y] [Fintype Z] {W : Side L Y}
  {V : Side L Z} {M : SBM L} {a : M.Domain} {θ θ' : ℝ}

theorem Below.at (h : W.Below M a θ) {s T : ℝ} (hs : 0 ≤ s) (hT : s+θ = T) (ht : 0 ≤ T)
    (r : Portion) (x : M.Domain) (hr : T*r.val = s) :
    W.operator M hs x ≤ M.iterateBP ht (M.blend r a x) ∧
      W.psi M s x.val ≤ M.psi T (M.blend r a x).val := by
  subst hT
  exact h hs ht r x hr

theorem append_psi (W : Side L Y) (V : Side L Z) {s : ℝ} (hs : 0 ≤ s) (x : M.Domain) :
    (W.append V).psi M s x.val = W.psi M s x.val+V.average (W.operator M hs x).val := by
  have h := W.append_potential V M hs x
  unfold potential at h
  change _ = _+V.average (W.operator M hs x).val at h
  linarith

theorem Below.iso (e : W.Iso V) (h : V.Below M a θ) : W.Below M a θ := by
  intro s hs ht r x hr
  have h₁ := h hs ht r x hr
  refine ⟨(e.operator_eq M hs x).symm ▸ h₁.1,?_⟩
  have h₂ := e.potential_eq M hs x
  unfold potential at h₂
  have h₃ : W.psi M s x.val = V.psi M s x.val := by linarith
  rw [h₃]
  exact h₁.2

/-- Independent channels add their bounds. -/
theorem Below.append (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (h : W.Below M a θ) (h' : V.Below M a θ') :
    (W.append V).Below M a (θ+θ') := by
  intro s hs ht q x hq
  obtain ⟨r,r',hr,hr',hm⟩ : ∃ r r' : Portion, (s+θ)*r.val = s ∧
      (s+(θ+θ'))*r'.val = s+θ ∧ r'.val*r.val = q.val := by
    rcases (add_nonneg hs hθ).eq_or_lt with h₀ | h₀
    · have hs₀ : s = 0 := by linarith
      have hθ₀ : θ = 0 := by linarith
      refine ⟨⟨1,by norm_num⟩,q,by simp [hs₀,hθ₀],?_,mul_one _⟩
      rw [hq,hs₀,hθ₀,add_zero]
    · have hT : 0 < s+(θ+θ') := by linarith
      refine ⟨⟨s/(s+θ),div_nonneg hs h₀.le,(div_le_one h₀).mpr (by linarith)⟩,
        ⟨(s+θ)/(s+(θ+θ')),div_nonneg h₀.le hT.le,(div_le_one hT).mpr (by linarith)⟩,
        mul_div_cancel₀ _ h₀.ne',mul_div_cancel₀ _ hT.ne',?_⟩
      have hq' : q.val = s/(s+(θ+θ')) := (eq_div_iff hT.ne').mpr (by linarith)
      change (s+θ)/(s+(θ+θ'))*(s/(s+θ)) = q.val
      rw [hq']
      field_simp
  have h₁ := h hs (add_nonneg hs hθ) r x hr
  have h₂ := h'.at (add_nonneg hs hθ) (by ring : s+θ+θ' = s+(θ+θ')) ht r' (M.blend r a x) hr'
  rw [M.blend_twice hm] at h₂
  have h₃ : V.applySide M (W.operator M hs x) ≤
      V.operator M (add_nonneg hs hθ) (M.blend r a x) := V.fuse_mono h₁.1
  constructor
  · have h₄ : (W.append V).operator M hs x = V.applySide M (W.operator M hs x) :=
      Subtype.ext (W.append_fuse V _)
    rw [h₄]
    exact h₃.trans h₂.1
  · rw [append_psi W V hs]
    have h₅ := V.average_mono h₁.1
    have h₆ : V.psi M (s+θ) (M.blend r a x).val = M.psi (s+θ) (M.blend r a x).val+
        V.average (M.iterateBP (add_nonneg hs hθ) (M.blend r a x)).val :=
      V.psi_formula M (add_nonneg hs hθ) _
    linarith [h₁.2,h₂.2]

/-- No marks are at most any marks. -/
theorem empty_below (hθ : 0 ≤ θ) : (empty L).Below M a θ := by
  intro s hs ht r x hr
  constructor
  · have h₁ : (empty L).operator M hs x = M.iterateBP hs x := Subtype.ext (empty_fuse _)
    rw [h₁]
    exact M.add_order x a r hs hθ hr
  · have h₁ : (empty L).psi M s x.val = M.psi s x.val := by
      have h := empty_potential M hs x
      unfold potential SBM.potential at h
      linarith
    rw [h₁]
    obtain ⟨b,_,hb⟩ := M.bound
    have hF := MarkTest.entropy_tame M (t := s+θ) ht hb
    refine (hF.merge_le x a r hs hθ hr (g := fun _ v => Λ (M.mass s v))
      (fun _ => M.lambda_mass_cont s) (fun k v => ?_) (M.site_sum hs x.val)).trans_eq
        (M.site_sum ht _).tsum_eq
    have hm := M.mass_pos s v
    have h₂ := hF.reserve (s := s) a.property hθ v ∅ (1-M.mass s v)
      (fun _ => log (M.mass s v)) (fun j u => by
        rw [← Finset.mul_sum]
        exact SBM.entropy_tangent (M.mass_pos _ _) hm)
    simp only [Finset.sum_empty,sub_zero,mul_one,zero_add,← Finset.mul_sum] at h₂
    refine Eq.trans_le ?_ h₂
    change Λ (M.mass s v) = 1-M.mass s v+log (M.mass s v)*M.mass s v
    unfold Λ
    ring

theorem Below.mono (hθ : 0 ≤ θ) (hle : θ ≤ θ') (h : W.Below M a θ) : W.Below M a θ' := by
  have e : θ+(θ'-θ) = θ' := by ring
  rw [← e]
  intro s hs ht r x hr
  have h₁ := Below.append hθ (sub_nonneg.mpr hle) h
    (empty_below (M := M) (a := a) (sub_nonneg.mpr hle)) hs ht r x hr
  have i := Iso.unit W
  refine ⟨(i.operator_eq M hs x).symm.trans_le h₁.1,?_⟩
  have h₂ := i.potential_eq M hs x
  unfold potential at h₂
  linarith [h₁.2]

end Side

namespace Marks
open MeasureTheory Real
open scoped SBM
variable {L : Type u} [Fintype L] {Z : Type v} [Fintype Z] (ν : FiniteLaw Z) (w : Z → Msg L)

/-- The law of a random message of a finite list. -/
def cloud : Law L := pooled ν fun z => ⟨Measure.dirac (w z),inferInstance⟩

theorem cloud_eval {g : Msg L → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂(cloud ν w).toMeasure = ν.expect fun z => g (w z) := by
  apply Eq.trans (pooled_eval ν (fun z => ⟨Measure.dirac (w z),inferInstance⟩) hg)
  exact expect_congr _ fun _ => integral_dirac _ _

theorem cloud_draws (j : ℕ) {f : Children L j → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂draws (cloud ν w) j =
      (FiniteLaw.pi fun _ : Fin j => ν).expect fun z => f fun i => w (z i) := by
  induction j with
  | zero =>
    let v : Children L 0 := fun i => Fin.elim0 i
    have he (u : Children L 0) : f u = f v := congrArg f (Subsingleton.elim _ _)
    rw [integral_eq_const (Eventually.of_forall he)]
    simp only [he,expect_const]
  | succ j ih =>
    have hc : Continuous (Function.uncurry fun (v : Children L j) (u : Msg L) =>
        f (prepend u v)) := hf.comp (prepend_cont.comp continuous_swap)
    have hg := continuous_parametric_integral_of_continuous (μ := (cloud ν w).toMeasure)
      hc isCompact_univ
    simp only [Measure.restrict_univ] at hg
    rw [draws_cons _ _ hf]
    refine (ih hg).trans ?_
    rw [expect_cons]
    refine expect_congr _ fun z => ?_
    have hy : Continuous fun u : Msg L => f (prepend u fun i => w (z i)) :=
      hf.comp (prepend_cont.comp (continuous_id.prodMk continuous_const))
    refine (cloud_eval ν w hy).trans (expect_congr _ fun i => congrArg f ?_)
    funext l
    refine Fin.cases ?_ (fun d => ?_) l <;> simp [prepend]

theorem linear_supported (c : L → ℝ) : Supported (linearTest c) :=
  ⟨linear_cont c,fun _ => ⟨c,rfl,fun _ => le_rfl⟩⟩

variable {ν w}

theorem Under.prior {M : SBM L} {a : M.Domain} (h : Under ν w a.val) : M.HasPrior (cloud ν w) := by
  classical
  intro l
  rw [cloud_eval ν w (coord_cont l),← a.property l]
  have he (c : ℝ) (u : Msg L) : linearTest (fun i => if i = l then c else 0) u = c*u.val l := by
    simp [linearTest]
  have h₁ := h _ (linear_supported fun i => if i = l then 1 else 0)
  have h₂ := h _ (linear_supported fun i => if i = l then -1 else 0)
  simp only [he,one_mul,neg_mul,expect_neg,integral_neg] at h₁ h₂
  linarith

theorem Under.le {M : SBM L} {a : M.Domain} (h : Under ν w a.val) :
    (⟨cloud ν w,h.prior⟩ : M.Domain) ≤ a := fun f hf =>
  (cloud_eval ν w hf.1).trans_le (h f hf)

variable {M : SBM L} {τ : ℝ} {K : Finset ℕ} (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ)

theorem strength_degree (h : M.HasPrior (cloud ν w)) (a : L) :
    strength M ν w a = M.degree a := by
  rw [← M.field_mean h a]
  exact (cloud_eval ν w (M.field_cont a)).symm

/-- The mean over the outcomes of a handful of marks. -/
theorem shown_mean {φ : Shown K Z → ℝ} {G : ∀ j, Children L j → ℝ} (hG : ∀ j, Continuous (G j))
    (hφ : ∀ (j : K) (z : Fin j → Z), φ (some ⟨j,z⟩) = G j fun i => w (z i)) :
    (handful M w K hν hτ).base.expect φ =
      (handful M w K hν hτ).base.weight none*φ none+
        ∑ j ∈ K, pois τ j*∫ u, G j u ∂draws (cloud ν w) j := by
  rw [expect,Fintype.sum_option,Fintype.sum_sigma]
  congr 1
  rw [← Finset.sum_coe_sort K fun j => pois τ j*∫ u, G j u ∂draws (cloud ν w) j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cloud_draws ν w j (hG j),expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hφ]
  change exp (-(τ*1))*(τ^(j:ℕ)/(j:ℕ).factorial)*(∏ i, ν.weight (z i)*1)*_ =
    pois τ j*((∏ i, ν.weight (z i))*_)
  simp only [mul_one,pois]
  ring

section outcome
variable (h : M.HasPrior (cloud ν w)) {k : ℕ} (v : Children L k) (s : ℝ)
include h

theorem shown_ratio (j : K) (z : Fin j → Z) (a : L) :
    ((handful M w K hν hτ).kernel a).weight (some ⟨j,z⟩)/
      (handful M w K hν hτ).base.weight (some ⟨j,z⟩)*M.star s a v =
      M.star (s+τ) a (Fin.append v fun i => w (z i)) := by
  have h₁ : 0 < ∏ i, ν.weight (z i) := Finset.prod_pos fun i _ => hν _
  rw [M.star_append]
  change exp (-(τ*strength M ν w a))*(τ^(j:ℕ)/(j:ℕ).factorial)*
    (∏ i, ν.weight (z i)*M.field a (w (z i)))/
      (exp (-(τ*1))*(τ^(j:ℕ)/(j:ℕ).factorial)*∏ i, ν.weight (z i)*1)*M.star s a v = _
  rw [strength_degree h,Finset.prod_mul_distrib]
  simp only [mul_one]
  rw [show -(τ*M.degree a) = -τ+-τ*(M.degree a-1) by ring,exp_add]
  have h₂ : 0 < τ^(j:ℕ)/(j:ℕ).factorial := by positivity
  field_simp

theorem shown_factor (j : K) (z : Fin j → Z) :
    (handful M w K hν hτ).factor M s v (some ⟨j,z⟩) =
      M.mass (s+τ) (Fin.append v fun i => w (z i)) := by
  rw [Side.factor_sum]
  exact Finset.sum_congr rfl fun a _ => shown_ratio hν hτ h v s j z a

theorem shown_message (j : K) (z : Fin j → Z) :
    (handful M w K hν hτ).message M s v (some ⟨j,z⟩) =
      M.root (s+τ) (Fin.append v fun i => w (z i)) := by
  apply Subtype.ext
  funext a
  have h₁ := (handful M w K hν hτ).factor_type M s v (some ⟨j,z⟩) a
  rw [shown_ratio hν hτ h v s j z a,shown_factor hν hτ h v s j z,← M.root_weight] at h₁
  exact mul_left_cancel₀ (M.mass_pos _ _).ne' h₁

theorem hidden_factor (a : L) :
    (handful M w K hν hτ).base.weight none*((handful M w K hν hτ).factor M s v none*
      ((handful M w K hν hτ).message M s v none).val a) =
      M.star s a v*(1-∑ j ∈ K, pois (τ*M.degree a) j) := by
  rw [Side.factor_type]
  have h₁ := ((handful M w K hν hτ).full none).ne'
  rw [← mul_assoc,mul_div_cancel₀ _ h₁,mul_comm]
  change _*(1-∑ j ∈ K, pois (τ*strength M ν w a) j) = _
  rw [strength_degree h]

end outcome

theorem handful_exact (h : M.HasPrior (cloud ν w)) :
    (handful M w K hν hτ).Below M ⟨cloud ν w,h⟩ τ := by
  intro s hs ht r x hr
  let W := handful M w K hν hτ
  let y : M.Domain := ⟨cloud ν w,h⟩
  obtain ⟨b,_,hb⟩ := M.bound
  have f₁ {k : ℕ} (v : Children L k) (j : K) (z : Fin j → Z) : W.factor M s v (some ⟨j,z⟩) =
      M.mass (s+τ) (Fin.append v fun i => w (z i)) := shown_factor hν hτ h v s j z
  have f₂ {k : ℕ} (v : Children L k) (j : K) (z : Fin j → Z) : W.message M s v (some ⟨j,z⟩) =
      M.root (s+τ) (Fin.append v fun i => w (z i)) := shown_message hν hτ h v s j z
  have f₃ {k : ℕ} (v : Children L k) (a : L) : W.base.weight none*(W.factor M s v none*
      (W.message M s v none).val a) = M.star s a v*(1-∑ j ∈ K, pois (τ*M.degree a) j) :=
    hidden_factor hν hτ h v s a
  constructor
  · intro f hf
    let F : C(Msg L,ℝ) := ⟨f,hf.1⟩
    have hF := MarkTest.site_tame M ht hb F
    have h₁ : ∫ u, f u ∂(W.operator M hs x).val.toMeasure =
        ∫ u, W.test f u ∂M.BP s x.val := W.fuse_eval _ hf.1
    rw [h₁]
    refine (hF.merge_le x y r hs hτ.le hr (g := fun _ v => M.test s (W.test f) v)
      (fun _ => M.test_cont s (W.test_cont hf.1)) (fun k v => ?_)
        (M.series hs x.property (W.test_cont hf.1)).sum).trans_eq
          (M.series ht (M.blend r y x).property hf.1).sum.tsum_eq
    obtain ⟨c,he,hl⟩ := hf.2 (W.message M s v none)
    have h₂ := hF.reserve (s := s) y.property hτ.le v K 0 c (fun j u => by
      rw [zero_add]
      have h₃ : ∑ a, c a*M.star (s+τ) a (Fin.append v u) =
          M.mass (s+τ) (Fin.append v u)*linearTest c (M.root (s+τ) (Fin.append v u)) := by
        rw [linearTest,Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← M.root_weight]; ring
      rw [h₃]
      exact mul_le_mul_of_nonneg_left (hl _) (M.mass_pos _ _).le)
    refine Eq.trans_le ?_ h₂
    have h₃ := shown_mean (M := M) (K := K) hν hτ
      (φ := fun o => W.factor M s v o*f (W.message M s v o))
      (G := fun j u => M.test (s+τ) f (Fin.append v u))
      (fun j => (M.test_cont _ hf.1).comp (append_cont.comp (continuous_const.prodMk continuous_id)))
      (fun j z => by rw [f₁,f₂]; rfl)
    refine (W.transfer M f s v).symm.trans (h₃.trans ?_)
    have h₄ : W.base.weight none*(W.factor M s v none*f (W.message M s v none)) =
        ∑ a, c a*(M.star s a v*(1-∑ j ∈ K, pois (τ*M.degree a) j)) := by
      rw [← he,linearTest,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← f₃ v a]
        ring
    change W.base.weight none*(W.factor M s v none*f (W.message M s v none))+_ = _
    rw [h₄,zero_mul,add_zero,add_comm]
    rfl
  · have hF := MarkTest.entropy_tame M (t := s+τ) ht hb
    refine (hF.merge_le x y r hs hτ.le hr (g := fun _ v => W.node M s v)
      (fun _ => W.node_cont M s) (fun k v => ?_) (W.site_sum M hs x.val)).trans_eq
        (M.site_sum ht _).tsum_eq
    let q := W.factor M s v none
    have hq : 0 < q := W.factor_pos M s v none
    have h₂ := hF.reserve (s := s) y.property hτ.le v K (1-q) (fun _ => log q) (fun j u => by
      rw [← Finset.mul_sum]
      exact SBM.entropy_tangent (M.mass_pos _ _) hq)
    refine Eq.trans_le ?_ h₂
    have h₃ := shown_mean (M := M) (K := K) hν hτ (φ := fun o => Λ (W.factor M s v o))
      (G := fun j u => Λ (M.mass (s+τ) (Fin.append v u)))
      (fun j => (M.lambda_mass_cont _).comp
        (append_cont.comp (continuous_const.prodMk continuous_id)))
      (fun j z => by rw [f₁])
    refine h₃.trans ?_
    have h₄ : ∑ a, M.star s a v*(1-∑ j ∈ K, pois (τ*M.degree a) j) = W.base.weight none*q := by
      simp only [← f₃ v,← Finset.mul_sum]
      rw [(W.message M s v none).property.2,mul_one]
    have h₅ : W.base.weight none = 1-∑ j ∈ K, pois τ j := by
      change 1-∑ j ∈ K, pois (τ*1) j = _
      rw [mul_one]
    rw [← Finset.mul_sum,h₄,← h₅]
    change W.base.weight none*Λ q+∑ j ∈ K, MarkTest.after (MarkTest.entropy M (s+τ)) _ τ j v = _
    unfold Λ
    ring

/-- A handful of marks shows at most what the Poisson marks show. -/
theorem handful_below (M : SBM L) : HandfulBelow.{u,v} M := by
  intro Z _ ν w τ K hν hτ a hu s hs ht r x hr
  have h₁ := handful_exact (K := K) hν hτ hu.prior hs ht r x hr
  have h₂ := M.blend_left r hu.le x
  exact ⟨h₁.1.trans (M.bp_increasing ht h₂),h₁.2.trans (M.psi_mono ht h₂)⟩

end Marks
end Visibility

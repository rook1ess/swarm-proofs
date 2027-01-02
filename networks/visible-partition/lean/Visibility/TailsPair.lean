module
public import Visibility.GroupsTasks
public import Visibility.GroupsChord

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Divided by the squared distance of a pair, the relative entropies towards a
message form a totally bounded family of convex functions. Finitely many of them
therefore control all pairs at once. -/

set_option linter.unusedSectionVars false

namespace Split
open MeasureTheory Real SBM Walk Leaf
variable {C : Type*} [Fintype C] (N : SBM C) {d : ℝ}

theorem edge_cont (u v : Msg C) : Continuous (edgeKL N u v) := by
  have hu := N.link_cont_right u
  have hv := N.link_cont_right v
  unfold edgeKL intensityKL
  fun_prop (disch := exact fun w => (N.link_pos _ w).ne')

/-- The relative entropy of a pair is a convex function of the message. -/
theorem edge_supported (u v : Msg C) : Supported (edgeKL N u v) := by
  refine ⟨edge_cont N u v,fun z => ?_⟩
  have hp := N.link_pos u z
  have hq := N.link_pos v z
  let r := N.link u z/N.link v z
  have hr : 0 < r := div_pos hp hq
  have hl (w : Msg C) : linearTest (fun e => log r*N.field e u+(1-r)*N.field e v) w =
      log r*N.link u w+(1-r)*N.link v w := by
    rw [N.link_comm u w,N.link_comm v w,← N.link_linear w u,← N.link_linear w v]
    unfold linearTest
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hk (w : Msg C) : edgeKL N u v w-(log r*N.link u w+(1-r)*N.link v w) =
      intensityKL (N.link u w) (N.link v w*r) := by
    have h₁ := (N.link_pos u w).ne'
    have h₂ := (N.link_pos v w).ne'
    unfold edgeKL intensityKL
    rw [log_mul h₂ hr.ne']
    ring
  refine ⟨fun e => log r*N.field e u+(1-r)*N.field e v,?_,fun w => ?_⟩
  · have h := hk z
    have e : N.link v z*r = N.link u z := mul_div_cancel₀ _ hq.ne'
    rw [e] at h
    have h₀ : intensityKL (N.link u z) (N.link u z) = 0 := by unfold intensityKL; ring
    rw [hl]
    linarith
  · rw [hl]
    have := KL_nonneg (N.link_pos u w) (mul_pos (N.link_pos v w) hr)
    linarith [hk w]

/-- A mean of inverse intensities that is continuous for all arguments. -/
def safeMean (d : ℝ) (x : ℝ × ℝ) : ℝ := ∫ s in (0:ℝ)..1,
  (1-max 0 (min s 1))/(max x.2 d+max 0 (min s 1)*(max x.1 d-max x.2 d))

theorem safeMean_cont (hd : 0 < d) : Continuous (safeMean d) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
  have h₀ : 0 ≤ max 0 (min z.2 1) := le_max_left _ _
  have h₁ : max 0 (min z.2 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right z.1.1 d) h₀
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right z.1.2 d) (sub_nonneg.mpr h₁)
  have h₄ : d ≤ max z.1.2 d+max 0 (min z.2 1)*(max z.1.1 d-max z.1.2 d) := by linarith
  exact (hd.trans_le h₄).ne'

theorem safeMean_eq {p q : ℝ} (hp : d ≤ p) (hq : d ≤ q) : safeMean d (p,q) = inverseMean p q := by
  unfold safeMean inverseMean
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [max_eq_left hp,max_eq_left hq,min_eq_left hs.2,max_eq_right hs.1]

/-- The relative entropies divided by the squared distance. -/
def scaled : Set C(Msg C,ℝ) :=
  {f | ∃ u v, 0 < gapSq u v ∧ ∀ w, f w*gapSq u v = edgeKL N u v w}

theorem scaled_supported {f : C(Msg C,ℝ)} (hf : f ∈ scaled N) : Supported f := by
  obtain ⟨u,v,hg,h⟩ := hf
  refine ⟨f.continuous,fun z => ?_⟩
  obtain ⟨c,h₁,h₂⟩ := (edge_supported N u v).2 z
  have hl (w : Msg C) : linearTest (fun e => c e/gapSq u v) w = linearTest c w/gapSq u v := by
    unfold linearTest
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun e => c e/gapSq u v,?_,fun w => ?_⟩
  · rw [hl,h₁,← h,mul_div_cancel_right₀ _ hg.ne']
  · rw [hl,div_le_iff₀ hg,h]
    exact h₂ w

theorem scaled_bounded : TotallyBounded (scaled N) := by
  obtain ⟨d,b,hd,_,hw⟩ := N.two_sided_bound
  let Φ : ((C → ℝ) × (Msg C × Msg C)) × Msg C → ℝ := fun z =>
    (∑ c, z.1.1 c*N.field c z.2)^2*safeMean d (N.link z.1.2.1 z.2,N.link z.1.2.2 z.2)
  have hΦ : Continuous Φ := by
    refine Continuous.mul ((continuous_finsetSum _ fun c _ => ?_).pow 2)
      ((safeMean_cont hd).comp (Continuous.prodMk ?_ ?_))
    · exact ((continuous_apply c).comp (continuous_fst.comp continuous_fst)).mul
        ((N.field_cont c).comp continuous_snd)
    · exact N.link_cont.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
    · exact N.link_cont.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
  let Ψ := ContinuousMap.curry ⟨Φ,hΦ⟩
  let K : Set ((C → ℝ) × (Msg C × Msg C)) :=
    (Set.univ.pi fun _ => Set.Icc (-1:ℝ) 1) ×ˢ Set.univ
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  refine (hK.image Ψ.continuous).totallyBounded.subset ?_
  rintro f ⟨u,v,hg,h⟩
  let r := √(gapSq u v)
  have hr : 0 < r := sqrt_pos.mpr hg
  have hr₂ : r^2 = gapSq u v := sq_sqrt hg.le
  refine ⟨(fun c => (u.val c-v.val c)/r,(u,v)),⟨fun c _ => ?_,Set.mem_univ _⟩,?_⟩
  · have h₁ : |u.val c-v.val c| ≤ r := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (Finset.single_le_sum (f := fun c => (u.val c-v.val c)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c))
    change (u.val c-v.val c)/r ∈ Set.Icc (-1:ℝ) 1
    rw [Set.mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,neg_one_mul,one_mul]
    exact abs_le.mp h₁
  · ext w
    change (∑ c, (u.val c-v.val c)/r*N.field c w)^2*safeMean d (N.link u w,N.link v w) = f w
    have h₁ : ∑ c, (u.val c-v.val c)/r*N.field c w = (N.link u w-N.link v w)/r := by
      rw [link_diff,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h₂ : f w = edgeKL N u v w/gapSq u v := (eq_div_iff hg.ne').mpr (h w)
    rw [h₁,h₂,safeMean_eq (link_mem hw u w).1 (link_mem hw v w).1,div_pow,hr₂]
    unfold edgeKL
    rw [kl_inverse (N.link_pos u w) (N.link_pos v w)]
    ring

end Split

namespace SBM
open Split Leaf
universe u
variable {C : Type u} [Fintype C]

theorem pair_net (N : SBM C) : PairNet N := by
  classical
  intro ε hε
  have hε₃ : 0 < ε/3 := by positivity
  obtain ⟨t,ht,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded (scaled_bounded N) (ε/3) hε₃
  refine ⟨hf.toFinset,ε/3,hε₃,
    fun f h => scaled_supported N (ht (hf.mem_toFinset.mp h)),?_⟩
  intro I J _ _ μ ν w w' h u v
  have hg := gapSq_nonneg u v
  rcases hg.eq_or_lt with h₀ | h₀
  · have he : u = v := by
      apply Subtype.ext
      funext c
      have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h₀.symm c
        (Finset.mem_univ c)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₁)
    subst he
    have h₁ (z : Msg C) : edgeKL N u u z = 0 := by unfold edgeKL intensityKL; ring
    simp only [h₁,expect_const,← h₀,mul_zero,add_zero]
    exact le_rfl
  · let f : C(Msg C,ℝ) := ⟨fun z => edgeKL N u v z/gapSq u v,(edge_cont N u v).div_const _⟩
    have hfm : f ∈ scaled N := ⟨u,v,h₀,fun z => div_mul_cancel₀ _ h₀.ne'⟩
    obtain ⟨g,hgt,hgd⟩ := Set.mem_iUnion₂.mp (hcov hfm)
    have hn (z : Msg C) : |f z-g z| ≤ ε/3 := by
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist z).trans (Metric.mem_ball.mp hgd).le
    have h₁ : μ.expect (fun i => f (w i)) ≤ μ.expect (fun i => g (w i))+ε/3 := by
      rw [← μ.expect_const (ε/3),← expect_add]
      exact expect_mono _ fun i => by linarith [(abs_le.mp (hn (w i))).2]
    have h₂ : ν.expect (fun j => g (w' j)) ≤ ν.expect (fun j => f (w' j))+ε/3 := by
      rw [← ν.expect_const (ε/3),← expect_add]
      exact expect_mono _ fun j => by linarith [(abs_le.mp (hn (w' j))).1]
    have h₃ := h g (hf.mem_toFinset.mpr hgt)
    have h₄ : μ.expect (fun i => f (w i)) ≤ ν.expect (fun j => f (w' j))+ε := by linarith
    have e {Q : Type} [Fintype Q] (ξ : FiniteLaw Q) (x : Q → Msg C) :
        ξ.expect (fun q => edgeKL N u v (x q)) = gapSq u v*ξ.expect fun q => f (x q) := by
      rw [← expect_mul_left]
      exact expect_congr _ fun q => (mul_div_cancel₀ _ h₀.ne').symm
    rw [e,e]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hg
    linarith

end SBM
end Visibility

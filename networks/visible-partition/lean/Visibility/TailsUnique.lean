module
public import Visibility.TailsWhole
public import Visibility.ClockStability
public import Visibility.GroupsPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A network whose channel is almost as good as the marks that complete it to a
larger density has only best laws close to the maximizing law at that density. -/

set_option linter.unusedSectionVars false

namespace SBM
open MeasureTheory Real MarkFlow Visibility.Star
open scoped SBM
universe u v
variable {L : Type u} [Fintype L] (M : SBM L)

/-- The mean entropy relative to the prior grows in the convex order. -/
theorem whole_mono {x y : M.Domain} (h : x ≤ y) :
    ∫ u, M.whole u ∂x.val.toMeasure ≤ ∫ u, M.whole u ∂y.val.toMeasure := by
  classical
  have hc (a : L) : Continuous fun u : Msg L => Λ (u.val a/M.prior.weight a) :=
    lam_cont.comp ((coord_cont a).div_const _)
  have he (z : M.Domain) : ∫ u, M.whole u ∂z.val.toMeasure =
      ∑ a, M.prior.weight a*∫ u, Λ (u.val a/M.prior.weight a) ∂z.val.toMeasure := by
    unfold whole
    rw [integral_finsetSum _ fun a _ => (compact_int (hc a)).const_mul _]
    simp only [integral_const_mul]
  rw [he,he]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (M.full a).le
  let p := M.prior.weight a
  have hp : 0 < p := M.full a
  let G := fun (z : M.Domain) (δ : ℝ) =>
    ∫ u : Msg L, Λ ((1-δ)*(u.val a/p)+δ) ∂z.val.toMeasure
  have hG (z : M.Domain) : Tendsto (G z) (𝓝[>] 0)
      (𝓝 (∫ u, Λ (u.val a/M.prior.weight a) ∂z.val.toMeasure)) := by
    have hj : Continuous (Function.uncurry fun (δ : ℝ) (u : Msg L) =>
        Λ ((1-δ)*(u.val a/p)+δ)) := by
      apply lam_cont.comp
      exact ((continuous_const.sub continuous_fst).mul
        (((coord_cont a).comp continuous_snd).div_const _)).add continuous_fst
    have hk := continuous_parametric_integral_of_continuous (μ := z.val.toMeasure) hj isCompact_univ
    simp only [Measure.restrict_univ] at hk
    have h₀ := (hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [sub_zero,one_mul,add_zero] using h₀
  refine le_of_tendsto_of_tendsto (hG x) (hG y) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
  let g := fun i : L => (1-δ)*((if i = a then 1 else 0)/p)+δ
  have hg : ReplicaMetric.Box δ (1/p+1) g := by
    intro i
    have h₁ : 0 < 1/p := by positivity
    unfold g
    split
    · constructor
      · have := mul_nonneg (sub_nonneg.mpr hδ.2.le) h₁.le
        linarith
      · have := mul_le_mul_of_nonneg_right (show 1-δ ≤ 1 by linarith [hδ.1]) h₁.le
        linarith [hδ.2]
    · constructor
      · simp
      · simp only [zero_div,mul_zero,zero_add]
        linarith [hδ.2]
  have hl (u : Msg L) : linearTest g u = (1-δ)*(u.val a/p)+δ := by
    unfold linearTest g
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,u.property.2,mul_one]
    congr 1
    simp [div_eq_inv_mul,mul_assoc]
  have hs := h _ (Rate.lam_supported hδ.1 hg)
  change ∫ u, Λ (linearTest g u) ∂x.val.toMeasure ≤ ∫ u, Λ (linearTest g u) ∂y.val.toMeasure at hs
  simpa only [hl] using hs

/-- The information of a channel grows by at most as much as the mean entropy
relative to the prior. -/
theorem average_whole {Y : Type*} [Fintype Y] (W : Side L Y) {x y : M.Domain} (h : x ≤ y) :
    W.average y.val-W.average x.val ≤
      (∫ u, M.whole u ∂y.val.toMeasure)-∫ u, M.whole u ∂x.val.toMeasure := by
  have h₁ := M.whole_mono (x := ⟨W.fuse x.val,W.fuse_prior x.property⟩)
    (y := ⟨W.fuse y.val,W.fuse_prior y.property⟩) (W.fuse_mono h)
  rw [W.fuse_whole M x,W.fuse_whole M y] at h₁
  linarith

theorem blend_joint (a : M.Domain) :
    Continuous fun z : Portion × M.Domain => M.blend z.1 a z.2 := by
  apply Continuous.subtype_mk
  apply Walk.continuous_law
  intro f
  have he (z : Portion × M.Domain) : eval f (M.blend z.1 a z.2).val =
      (1-z.1.val)*eval f a.val+z.1.val*eval f z.2.val := M.blend_eval _ _ _ f.continuous
  change Continuous fun z : Portion × M.Domain => eval f (M.blend z.1 a z.2).val
  simp only [he]
  have h₁ : Continuous fun z : Portion × M.Domain => z.1.val :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h₁).mul continuous_const).add (h₁.mul
    ((eval_cont f).comp (continuous_subtype_val.comp continuous_snd)))

variable [DecidableEq L] [Nonempty L] {T ρ : ℝ} {a : M.Domain}

/-- Laws that almost solve the equation with marks held at a maximizing law, and
have almost its value, are close to it. -/
theorem near_held (hT : 0 < T) (ha : M.Maximizes T a.val) (hρ : ρ < 1) (f : C(Msg L,ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ (r : Portion) (b c : M.Domain), r.val ≤ ρ →
      (∀ g : C(Msg L,ℝ), |eval g b.val-eval g c.val| ≤ η*‖g‖) →
      c ≤ M.iterateBP hT.le (M.blend r a b) →
      (noisy (L := L)).average (M.iterateBP hT.le (M.blend r a b)).val-
        (noisy (L := L)).average c.val ≤ η →
      M.heldValue T r a a ≤ M.heldValue T r a b+2*η → |eval f b.val-eval f a.val| < ε := by
  by_contra! hn
  choose r b c hr hg ho hl hv hf using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let z := fun n => ((r n,b n),c n)
  let w := (U.map z).lim
  have hw : Tendsto z (U : Filter ℕ) (𝓝 w) := (U.map z).le_nhds_lim
  obtain ⟨⟨r₀,b₀⟩,c₀⟩ := w
  have hrb : Tendsto (fun n => (r n,b n)) (U : Filter ℕ) (𝓝 (r₀,b₀)) :=
    (continuous_fst.tendsto _).comp hw
  have hr₀ : Tendsto r (U : Filter ℕ) (𝓝 r₀) := (continuous_fst.tendsto _).comp hrb
  have hb₀ : Tendsto b (U : Filter ℕ) (𝓝 b₀) := (continuous_snd.tendsto _).comp hrb
  have hc₀ : Tendsto c (U : Filter ℕ) (𝓝 c₀) := (continuous_snd.tendsto _).comp hw
  have hz : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have he (g : C(Msg L,ℝ)) : Continuous fun x : M.Domain => eval g x.val :=
    (eval_cont g).comp continuous_subtype_val
  have hbc : b₀ = c₀ := by
    apply Subtype.ext
    apply Star.ext_law
    intro g
    have h₁ := ((((he g).tendsto b₀).comp hb₀).sub (((he g).tendsto c₀).comp hc₀)).abs
    have h₂ := hz.mul_const ‖g‖
    rw [zero_mul] at h₂
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => hg n g)))
  have hB := (((M.bp_continuous hT.le).comp (M.blend_joint a)).tendsto (r₀,b₀)).comp hrb
  have ho₀ : c₀ ≤ M.iterateBP hT.le (M.blend r₀ a b₀) :=
    le_of_tendsto_of_tendsto hc₀ hB (Eventually.of_forall ho)
  have hN : Continuous fun x : M.Domain => (noisy (L := L)).average x.val :=
    he (ReplicaMetric.costTest (noisy (L := L)))
  have hl₀ : (noisy (L := L)).average (M.iterateBP hT.le (M.blend r₀ a b₀)).val ≤
      (noisy (L := L)).average c₀.val := by
    have h₁ := ((hN.tendsto _).comp hB).sub ((hN.tendsto c₀).comp hc₀)
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto h₁ hz (Eventually.of_forall hl))
  have hs : c₀ = M.iterateBP hT.le (M.blend r₀ a b₀) := Rate.noisy_strict ho₀ hl₀
  have hH (x : Portion → M.Domain → M.Domain)
      (hx : Continuous fun z : Portion × M.Domain => x z.1 z.2) :
      Continuous fun z : Portion × M.Domain => M.heldValue T z.1 a (x z.1 z.2) := by
    have h₁ : Continuous fun z : Portion × M.Domain => z.1.val :=
      continuous_subtype_val.comp continuous_fst
    have h₂ := (M.psi_continuous hT.le).comp (continuous_subtype_val.comp
      ((M.blend_joint a).comp (continuous_fst.prodMk hx)))
    have h₃ := M.pair_cont.comp (hx.prodMk hx)
    exact h₂.sub (((continuous_const.mul h₁).mul h₃).div_const 2)
  have hv₀ : M.heldValue T r₀ a a ≤ M.heldValue T r₀ a b₀ := by
    have h₁ := ((hH (fun _ _ => a) continuous_const).tendsto (r₀,b₀)).comp hrb
    have h₂ := (((hH (fun _ x => x) continuous_snd).tendsto (r₀,b₀)).comp hrb).add
      (hz.const_mul 2)
    rw [mul_zero,add_zero] at h₂
    exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall hv)
  have hr₁ : r₀.val < 1 := (le_of_tendsto ((continuous_subtype_val.tendsto r₀).comp hr₀)
    (Eventually.of_forall hr)).trans_lt hρ
  have hfin : a = b₀ := M.held_unique hT ha r₀ hr₁ (by rw [← hs,hbc]) hv₀
  have h₁ := ((((he f).tendsto b₀).comp hb₀).sub_const (eval f a.val)).abs
  rw [← hfin,sub_self,abs_zero] at h₁
  exact (ge_of_tendsto h₁ (Eventually.of_forall hf)).not_gt hε

/-- The best laws of an almost balanced network. -/
theorem near_unique (hT : 0 < T) (ha : M.Maximizes T a.val) : NearUnique.{u,v} M T a := by
  intro s hs f ε hε
  obtain ⟨η,hη,h⟩ := M.near_held hT ha (ρ := s/T) ((div_lt_one hT).mpr hs) f hε
  refine ⟨η,hη,?_⟩
  intro x hx hxs Y Z _ _ W E hW hloss hE b hb
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = T-x := ⟨_,rfl⟩
  rw [← hθ] at hW hloss
  have hT' : T = x+θ := by linarith
  subst hT'
  have hθ₀ : 0 < θ := by linarith
  let r : Portion := ⟨x/(x+θ),(div_pos hx hT).le,(div_le_one hT).mpr (by linarith)⟩
  have hr : (x+θ)*r.val = x := mul_div_cancel₀ x hT.ne'
  have hr' : (x+θ)*(1-r.val) = θ := by linarith [mul_sub (x+θ) 1 r.val]
  have below (y : M.Domain) := hW hx.le hT.le r y hr
  have hfix : M.iterateBP hT.le a = a := (M.iter_eq_iff hT.le a).mpr ha.1
  have top (y : M.Domain) : (x+θ)*M.pair M.top (M.blend r a y) =
      θ*M.pair M.top a+x*M.pair M.top y := by
    rw [M.pair_blend,mul_add,← mul_assoc,← mul_assoc,hr,hr']
  let c := W.operator M hx.le b
  have i₁ := W.psi_side M hx.le b
  have i₂ := M.psi_whole hT.le (M.blend r a b)
  rw [top] at i₂
  refine h r b c ((div_le_div_iff_of_pos_right hT).mpr hxs)
    (Tails.thin_best hE hb).1 (below b).1 ?_ ?_
  · refine (M.average_whole noisy (below b).1).trans ?_
    have := (below b).2
    change ∫ u, M.whole u ∂(M.iterateBP hT.le (M.blend r a b)).val.toMeasure-
      ∫ u, M.whole u ∂(W.operator M hx.le b).val.toMeasure ≤ η
    linarith
  · have j₁ := W.psi_side M hx.le a
    have j₂ := M.psi_whole hT.le a
    have hle : W.operator M hx.le a ≤ a := by
      have := (below a).1
      rwa [M.blend_self,hfix] at this
    have j₃ := M.whole_mono hle
    rw [hfix] at j₂
    have j₄ := top a
    rw [M.blend_self] at j₄
    obtain ⟨y,hy,hp⟩ := W.orbit_fixed M hx.le a (Or.inr hle)
    have j₅ := (hp.trans (W.peak_ge M hx.le hy)).trans (W.peak_mono E M hx.le)
    rw [← hb.peak,W.append_potential E M hx.le] at j₅
    have j₆ := E.average_le hE.1 (W.operator M hx.le b).val
    have j₇ := (below b).2
    have p₁ : W.potential M x a.val = W.psi M x a.val-x*(M.pair a a/2) := rfl
    have p₂ : W.potential M x b.val = W.psi M x b.val-x*(M.pair b b/2) := rfl
    have p₃ : M.heldValue (x+θ) r a a = M.psi (x+θ) a.val-x*(M.pair a a/2) := by
      unfold heldValue
      rw [M.blend_self,hr]
      ring
    have p₄ : M.heldValue (x+θ) r a b =
        M.psi (x+θ) (M.blend r a b).val-x*(M.pair b b/2) := by
      unfold heldValue
      rw [hr]
      ring
    change W.potential M x a.val ≤ W.potential M x b.val+
      E.average (W.operator M hx.le b).val at j₅
    rw [p₁,p₂] at j₅
    rw [p₃,p₄]
    linarith

end SBM
end Visibility

module
public import Visibility.GroupsTargets
public import Visibility.RateStrict
public import Visibility.Campbell

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The relative entropy of a tree, with a channel at the root, and the mean entropy
of the posterior of the root relative to the prior add up to the relative entropy of
the tree together with its root label, which is linear in the law of the messages. -/

set_option linter.unusedSectionVars false

namespace SBM
open MeasureTheory Real
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- Entropy of a message relative to the prior. -/
def whole (u : Msg L) : ℝ := ∑ a, M.prior.weight a*Λ (u.val a/M.prior.weight a)

theorem lam_cont : Continuous Λ := by
  unfold Λ
  exact (continuous_mul_log.sub continuous_id).add continuous_const

theorem whole_cont : Continuous M.whole :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    (lam_cont.comp ((coord_cont a).div_const _))

theorem star_log (t : ℝ) (a : L) {k : ℕ} (v : Children L k) :
    log (M.star t a v/M.prior.weight a) =
      -t*(M.degree a-1)+∑ i, log (M.field a (v i)) := by
  have hp := (M.full a).ne'
  have h : M.star t a v/M.prior.weight a =
      exp (-t*(M.degree a-1))*∏ i, M.field a (v i) := by
    unfold star
    field_simp
  rw [h,log_mul (exp_pos _).ne' (Finset.prod_pos fun i _ => M.field_pos a (v i)).ne',log_exp,
    log_prod (fun i _ => (M.field_pos a (v i)).ne')]

/-- The logarithms of the marks, weighted by one root label. -/
theorem log_moment {μ : Law L} (hm : M.HasPrior μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ v => M.star t a v*∑ i, log (M.field a (v i)))
      (t*((∫ u, M.field a u*log (M.field a u) ∂μ.toMeasure)*M.prior.weight a)) := by
  have hl : Continuous fun u : Msg L => log (M.field a u) :=
    (M.field_cont a).log fun u => (M.field_pos a u).ne'
  let D := fun k (i : Fin k) (v : Children L k) => M.star t a v*log (M.field a (v i))
  have hc (k) (i) : Continuous (D k i) :=
    (M.star_cont t a).mul (hl.comp (continuous_apply _))
  have hh (k) (i : Fin (k+1)) (v : Children L k) :
      ∫ u, D (k+1) i (insertChild i u v) ∂μ.toMeasure =
        (∫ u, M.field a u*log (M.field a u) ∂μ.toMeasure)*M.star t a v := by
    have eq (u) : D (k+1) i (insertChild i u v) =
        (M.field a u*log (M.field a u))*M.star t a v := by
      unfold D
      rw [M.star_insert]
      simp only [insertChild,Fin.insertNth_apply_same]
      ring
    simp only [eq,integral_mul_const]
  have he := sum_insertion D hc ((M.star_moment hm t a).scale
    (∫ u, M.field a u*log (M.field a u) ∂μ.toMeasure)) hh
  exact he.congr (fun _ _ => by simp only [D,Finset.mul_sum]) rfl

theorem root_split (t : ℝ) {k : ℕ} (v : Children L k) :
    Λ (M.mass t v)+M.test t M.whole v =
      ∑ a, (M.star t a v*(-t*(M.degree a-1))+M.star t a v*∑ i, log (M.field a (v i))-
        M.star t a v+M.prior.weight a) := by
  have hm := M.mass_pos t v
  have h (a : L) : M.mass t v*(M.prior.weight a*Λ ((M.root t v).val a/M.prior.weight a)) =
      M.star t a v*(-t*(M.degree a-1)+∑ i, log (M.field a (v i)))-
        M.star t a v*log (M.mass t v)-M.star t a v+M.mass t v*M.prior.weight a := by
    have hp := M.full a
    have hs := M.star_pos t a v
    have hr : (M.root t v).val a = M.star t a v/M.mass t v := rfl
    have e : log ((M.root t v).val a/M.prior.weight a) =
        log (M.star t a v/M.prior.weight a)-log (M.mass t v) := by
      rw [hr,div_right_comm,log_div (div_pos hs hp).ne' hm.ne']
    unfold Λ
    rw [e,star_log,hr]
    field_simp
  unfold test whole
  rw [Finset.mul_sum]
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    M.prior.total,mul_add]
  have e : ∑ a, M.star t a v = M.mass t v := rfl
  rw [e]
  unfold Λ
  ring

theorem pair_top (x : M.Domain) : M.pair M.top x =
    ∑ a, M.prior.weight a*((∫ u, M.field a u*log (M.field a u) ∂x.val.toMeasure)-
      M.degree a+1) := by
  classical
  have h₁ : M.pair M.top x = M.prior.expect fun a => M.probe x.val (Visibility.vertex a) :=
    M.full_eval (M.probe_cont x.val)
  rw [h₁]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  have hl (v : Msg L) : M.link (Visibility.vertex a) v = M.field a v := by
    unfold link Visibility.vertex
    simp
  have hc : Continuous fun u : Msg L => M.field a u*log (M.field a u) :=
    (M.field_cont a).mul ((M.field_cont a).log fun u => (M.field_pos a u).ne')
  change ∫ v, Λ (M.link (Visibility.vertex a) v) ∂x.val.toMeasure = _
  simp only [hl]
  unfold Λ
  have h₂ : Integrable (fun u => M.field a u*log (M.field a u)-M.field a u) x.val.toMeasure :=
    compact_int (hc.sub (M.field_cont a))
  rw [integral_add h₂ (integrable_const _),
    integral_sub (compact_int hc) (compact_int (M.field_cont a)),M.field_mean x.property]
  simp

/-- The entropy of the tree and of the posterior of its root. -/
theorem psi_whole (ht : 0 ≤ t) (x : M.Domain) :
    M.psi t x.val+∫ u, M.whole u ∂(M.iterateBP ht x).val.toMeasure = t*M.pair M.top x := by
  have h₁ : Moment x.val t (fun _ v => Λ (M.mass t v)) (M.psi t x.val) :=
    ⟨fun _ => M.lambda_mass_cont t,M.site_sum ht x.val⟩
  have h₂ := h₁.add (M.series ht x.property M.whole_cont)
  have h₃ := Moment.total fun a => ((((M.star_moment x.property t a).scale
    (-t*(M.degree a-1))).add (M.log_moment x.property t a)).sub
      (M.star_moment x.property t a)).add (Moment.const x.val t (M.prior.weight a))
  have h₄ := h₃.congr (g := fun k v => Λ (M.mass t v)+M.test t M.whole v) (fun k v => by
    rw [M.root_split]
    exact Finset.sum_congr rfl fun a _ => by ring) rfl
  have h₅ := h₂.sum.unique h₄.sum
  refine h₅.trans ?_
  rw [M.pair_top,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end SBM

namespace Side
open MeasureTheory Real
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L) {t : ℝ}

theorem cost_vertex (a : L) : W.cost (vertex a) = Pin.KL (W.kernel a) W.base := by
  classical
  have h : W.prob (vertex a) = W.kernel a := by
    apply weights_ext
    intro y
    exact linear_vertex (fun i => (W.kernel i).weight y) a
  rw [cost,h]

theorem average_top : W.average M.top.val =
    ∑ a, M.prior.weight a*Pin.KL (W.kernel a) W.base := by
  refine (M.full_eval W.cost_cont).trans ?_
  exact Finset.sum_congr rfl fun a _ => congrArg (M.prior.weight a * ·) (W.cost_vertex a)

theorem test_whole (u : Msg L) : W.test M.whole u =
    M.whole u+linearTest (fun a => Pin.KL (W.kernel a) W.base) u-W.cost u := by
  have h (y : Y) (a : L) :
      W.weight y u*(M.prior.weight a*Λ ((W.posterior y u).val a/M.prior.weight a)) =
      (W.kernel a).weight y*(u.val a*log (u.val a/M.prior.weight a)-u.val a)+
        (W.kernel a).weight y*log ((W.kernel a).weight y/W.base.weight y)*u.val a-
        (W.kernel a).weight y*u.val a*log (W.ratio y u)+W.weight y u*M.prior.weight a := by
    have hp := M.full a
    have hw := W.weight_pos y u
    have hk := W.positive a y
    have hb := W.full y
    have hr : (W.posterior y u).val a = (W.kernel a).weight y*u.val a/W.weight y u := rfl
    rcases (u.property.1 a).eq_or_lt with h₀ | h₀
    · rw [hr,← h₀]
      unfold Λ
      simp
    · have e : log ((W.posterior y u).val a/M.prior.weight a) =
          log (u.val a/M.prior.weight a)+log ((W.kernel a).weight y/W.base.weight y)-
            log (W.ratio y u) := by
        rw [hr,Side.ratio,log_div (by positivity) hp.ne',log_div (by positivity) hw.ne',
          log_mul hk.ne' h₀.ne',log_div h₀.ne' hp.ne',log_div hk.ne' hb.ne',
          log_div hw.ne' hb.ne']
        ring
      unfold Λ
      rw [e,hr]
      field_simp
      ring
  unfold test SBM.whole
  simp only [Finset.mul_sum,h]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have e₁ : ∑ y, ∑ a, (W.kernel a).weight y*(u.val a*log (u.val a/M.prior.weight a)-u.val a) =
      ∑ a, (u.val a*log (u.val a/M.prior.weight a)-u.val a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_mul,(W.kernel a).total,one_mul]
  have e₂ : ∑ y, ∑ a, (W.kernel a).weight y*log ((W.kernel a).weight y/W.base.weight y)*u.val a =
      linearTest (fun a => Pin.KL (W.kernel a) W.base) u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul]; rfl
  have e₃ : ∑ y, ∑ a, (W.kernel a).weight y*u.val a*log (W.ratio y u) = W.cost u := by
    rw [W.cost_formula]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; rfl
  have e₄ : ∑ y, ∑ a, W.weight y u*M.prior.weight a = 1 := by
    simp only [← Finset.mul_sum,M.prior.total,mul_one,W.total]
  have e₅ : ∑ a, M.prior.weight a*Λ (u.val a/M.prior.weight a) =
      ∑ a, (u.val a*log (u.val a/M.prior.weight a)-u.val a)+∑ a, M.prior.weight a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp := (M.full a).ne'
    unfold Λ
    field_simp
  rw [e₁,e₂,e₃,e₄,e₅,M.prior.total]
  ring

/-- A channel raises the mean entropy relative to the prior by the information it
gives about the label. -/
theorem fuse_whole (x : M.Domain) :
    ∫ u, M.whole u ∂(W.fuse x.val).toMeasure =
      (∫ u, M.whole u ∂x.val.toMeasure)+W.average M.top.val-W.average x.val := by
  rw [W.fuse_eval _ M.whole_cont]
  simp only [W.test_whole M]
  have hl := linear_cont fun a => Pin.KL (W.kernel a) W.base
  have h₁ : Integrable (fun u => M.whole u+linearTest (fun a => Pin.KL (W.kernel a) W.base) u)
      x.val.toMeasure := compact_int (M.whole_cont.add hl)
  rw [integral_sub h₁ (compact_int W.cost_cont),
    integral_add (compact_int M.whole_cont) (compact_int hl),M.linear_mean x.property,
    W.average_top M]
  congr 2
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem psi_side (ht : 0 ≤ t) (x : M.Domain) :
    W.psi M t x.val+∫ u, M.whole u ∂(W.operator M ht x).val.toMeasure =
      t*M.pair M.top x+W.average M.top.val := by
  have h₁ := M.psi_whole ht x
  have h₂ := W.fuse_whole M (M.iterateBP ht x)
  have h₃ := W.psi_formula M ht x
  change W.psi M t x.val = M.psi t x.val+W.average (M.iterateBP ht x).val at h₃
  change _+∫ u, M.whole u ∂(W.fuse (M.iterateBP ht x).val).toMeasure = _
  linarith

end Side
end Visibility

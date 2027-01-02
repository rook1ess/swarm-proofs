module
public import Visibility.RateStarStep
public import Visibility.PointBirth
public import Visibility.MarkedMotion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The message of a new vertex against its prediction by the recursion, for functions
that are small where the hidden part is small. The error is small relative to the
mean square of the hidden part, up to the dependence of the old vertices.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b K r ε t : ℝ}

/-- Small where the hidden part is small; `r` measures the hidden part elsewhere. -/
def Mild (M : SBM L) (π : Grouping L C) (K r : ℝ) (f : Msg L → ℝ) : Prop :=
  (∀ u, |f u| ≤ K*(rough M π u^2+r^2)) ∧
    ∀ u v, |f u-f v| ≤ K*(rough M π v+r+distance₁ u v)*distance₁ u v

/-- Young's inequality in the form used below. -/
theorem young {a J y ε K : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    6*K*(J*a) ≤ ε/2*(y*a^2)+18*K^2/ε*(J^2/y) := by
  have h : ε/2*(y*a^2)+18*K^2/ε*(J^2/y)-6*K*(J*a) = (ε*y*a-6*K*J)^2/(2*ε*y) := by
    field_simp
    ring
  have : 0 ≤ (ε*y*a-6*K*J)^2/(2*ε*y) := by positivity
  linarith

theorem mild_gap (hK : 0 ≤ K) (hr : 0 ≤ r) (hr₂ : r ≤ 2) (hε : 0 < ε) {f : Msg L → ℝ}
    (h : Mild M π K r f) {x y : ℝ} (hy : 0 < y) (u v : Msg L) :
    |x*f u-y*f v| ≤ ε*(y*(rough M π v^2+r^2))+
      (36*K+18*K^2/ε)*(jointGap x y u v^2/y) := by
  let J := jointGap x y u v
  let D := distance₁ u v
  let q := rough M π v
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ D := dist_nonneg' u v
  have hD₂ : D ≤ 2 := distance_le_two u v
  have hq : 0 ≤ q := rough_nonneg M π v
  have hq₂ : q ≤ 2 := rough_le M π v
  have h₁ : |x-y| ≤ J := mass_gap x y u v
  have h₂ : y*D ≤ 2*J := root_gap x y u v
  have hu : rough M π u ≤ q+2*D := rough_shift M π u v
  have hu₀ := rough_nonneg M π u
  have h₃ : J*D ≤ 2*(J^2/y) := by
    rw [mul_div_assoc',le_div_iff₀ hy]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hJ]
  have h₄ : rough M π u^2+r^2 ≤ 4*q+16*D+2*r := by
    have e₁ : rough M π u^2 ≤ (q+2*D)^2 := pow_le_pow_left₀ hu₀ hu 2
    nlinarith only [e₁,mul_nonneg hq (sub_nonneg.mpr hq₂),mul_nonneg hD (sub_nonneg.mpr hD₂),
      mul_nonneg hr (sub_nonneg.mpr hr₂),sq_nonneg (q-2*D)]
  have t₁ : |(x-y)*f u| ≤ K*(4*(J*q)+16*(J*D)+2*(J*r)) := by
    rw [abs_mul]
    calc
      _ ≤ J*(K*(4*q+16*D+2*r)) := mul_le_mul h₁
        ((h.1 u).trans (mul_le_mul_of_nonneg_left h₄ hK)) (abs_nonneg _) hJ
      _ = _ := by ring
  have t₂ : |y*(f u-f v)| ≤ K*(2*(J*q)+2*(J*r)+2*(J*D)) := by
    rw [abs_mul,abs_of_pos hy]
    calc
      _ ≤ y*(K*(q+r+D)*D) := mul_le_mul_of_nonneg_left (h.2 u v) hy.le
      _ = K*(q+r+D)*(y*D) := by ring
      _ ≤ K*(q+r+D)*(2*J) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have hs : x*f u-y*f v = (x-y)*f u+y*(f u-f v) := by ring
  rw [hs]
  apply ((abs_add_le _ _).trans (add_le_add t₁ t₂)).trans
  have t₃ := young (a := q+r) (J := J) (K := K) hy hε
  have t₄ : ε/2*(y*(q+r)^2) ≤ ε*(y*(q^2+r^2)) := by
    have e₁ : (q+r)^2 ≤ 2*(q^2+r^2) := by linarith only [sq_nonneg (q-r)]
    have e₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁ hy.le) hε.le
    linarith only [e₂]
  have t₅ : K*(18*(J*D)) ≤ K*(18*(2*(J^2/y))) := by gcongr
  have t₆ : 0 ≤ K*(J*r) := by positivity
  change _ ≤ ε*(y*(q^2+r^2))+(36*K+18*K^2/ε)*(J^2/y)
  linarith

variable {Y : Type v} [Fintype Y]

/-- The reference size of a function of this kind. -/
def scaleFn (M : SBM L) (π : Grouping L C) (r : ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => rough M π u^2+r^2,((rough_cont M π).pow 2).add continuous_const⟩

theorem marked_gap (W : Side L Y) (hK : 0 ≤ K) (hr : 0 ≤ r) (hr₂ : r ≤ 2) (hε : 0 < ε)
    {f : C(Msg L,ℝ)} (h : Mild M π K r f) {m n : ℝ} (hn : 0 < n) (q w : Msg L)
    (hw : ∀ a, 0 < w.val a) :
    |m*W.kernelTest f q-n*W.kernelTest f w| ≤ ε*(n*W.kernelTest (scaleFn M π r) w)+
      (36*K+18*K^2/ε)*∑ a, (m*q.val a-n*w.val a)^2/(n*w.val a) := by
  let Θ := 36*K+18*K^2/ε
  have hΘ : 0 ≤ Θ := by unfold Θ;positivity
  let e := fun a => m*q.val a-n*w.val a
  have hs (a : L) : 0 < n*w.val a := mul_pos hn (hw a)
  have hy (y : Y) : 0 < n*W.weight y w := mul_pos hn (W.weight_pos y w)
  have hJ (y : Y) : jointGap (m*W.weight y q) (n*W.weight y w) (W.posterior y q) (W.posterior y w) =
      ∑ a, (W.kernel a).weight y*|e a| := by
    unfold jointGap
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc,mul_assoc,W.bayes,W.bayes,← abs_of_pos (W.positive a y),← abs_mul,
      abs_of_pos (W.positive a y)]
    congr 1
    unfold e
    ring
  have hY (y : Y) : n*W.weight y w = ∑ a, (W.kernel a).weight y*(n*w.val a) := by
    unfold Side.weight linearTest
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hT (y : Y) : (∑ a, (W.kernel a).weight y*|e a|)^2/(n*W.weight y w) ≤
      ∑ a, (W.kernel a).weight y*(e a^2/(n*w.val a)) := by
    rw [div_le_iff₀ (hy y),hY y,mul_comm]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun a _ => mul_nonneg (W.positive a y).le (hs a).le
    · exact fun a _ => mul_nonneg (W.positive a y).le (div_nonneg (sq_nonneg _) (hs a).le)
    · intro a _
      apply le_of_eq
      rw [mul_mul_mul_comm,mul_div_cancel₀ _ (hs a).ne',mul_pow,sq_abs]
      ring
  have h₁ (y : Y) := mild_gap hK hr hr₂ hε h (x := m*W.weight y q) (hy y)
    (W.posterior y q) (W.posterior y w)
  have hl : m*W.kernelTest f q-n*W.kernelTest f w =
      ∑ y, (m*W.weight y q*f (W.posterior y q)-n*W.weight y w*f (W.posterior y w)) := by
    change m*(∑ y, _)-n*(∑ y, _) = _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hl]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, (ε*(n*(W.weight y w*scaleFn M π r (W.posterior y w)))+
        Θ*∑ a, (W.kernel a).weight y*(e a^2/(n*w.val a))) := Finset.sum_le_sum fun y _ => by
      have h₂ := h₁ y
      rw [hJ y] at h₂
      refine h₂.trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hT y) hΘ))
      change _ = ε*(n*(W.weight y w*(rough M π (W.posterior y w)^2+r^2)))
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul,(W.kernel a).total,one_mul]

/-- The value of a star for a function with a size bound. -/
theorem tame_star (he : M.Equitable π) (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (ht : 0 ≤ t) {W : Side L Y} (hW : W.Coarse π)
    (μ : Law L) {f : C(Msg L,ℝ)} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : Tame M π f α β γ) :
    |M.bpValue t μ (W.kernelTest f)| ≤
      Real.exp (t*(2*spread d b))*(α+(β*inner M π μ+γ*inner₂ M π μ)) := by
  let c := spread d b
  have hc : 0 ≤ c := zero_le_one.trans (spread_one hd hb hb')
  have hm₁ := inner_nonneg M π μ
  have hm₂ := inner₂_nonneg M π μ
  have hA : Spreads M π (grow M μ) c (inner M π μ) (inner₂ M π μ) := fun f α β γ h₁ h₂ h₃ h =>
    tame_grow he hd hb hw h₁ h₂ h₃ le_rfl le_rfl h
  have s₁ := M.bpValue_sum ht μ (W.kernelTest f)
  have h' (k : ℕ) := layer_start (M := M) W t f μ k
  unfold layer at h'
  simp only [h'] at s₁
  have s₂ := majorant_sum t 1 (2*c) (α+(β*inner M π μ+γ*inner₂ M π μ))
  rw [mul_one] at s₂
  refine sum_bound s₁ s₂ fun k => ?_
  rw [abs_mul,abs_of_nonneg (pois_nonneg ht k),one_pow,mul_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht k)
  have hk (x : Msg L) (hx : blur M π x = x) : |((grow M μ^k) f) x| ≤
      (2*c)^k*(α+(β*inner M π μ+γ*inner₂ M π μ)) := by
    have h := hA.power hc hm₁ hm₂ hα hβ hγ hf k x
    rw [rough_class M π hx,mul_zero,zero_pow two_ne_zero,mul_zero,add_zero,add_zero] at h
    apply h.trans
    have h₁ : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h₂ : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [mul_pow,mul_comm ((2:ℝ)^k),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₃ : 0 ≤ β*inner M π μ+γ*inner₂ M π μ := by positivity
    exact (add_le_add (le_mul_of_one_le_left hα h₂)
      (mul_le_mul_of_nonneg_right h₁ h₃)).trans_eq (mul_add _ _ _).symm
  exact (start_bound he hW ht hk _).trans_eq (by ring)

variable [DecidableEq L]

/-- The message of a new vertex against its prediction. -/
theorem refined_birth (he : M.Equitable π) (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ a, ρ ≤ M.prior.weight a) (T : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) [NeZero n] (t r : ℝ) (Q : FiniteLaw (Labels n L))
      {Y : Type v} [Fintype Y] (W : Side L Y) (f : C(Msg L,ℝ)), Astra.Binary.Small (t/n) b → 0 < t → t ≤ T →
      W.Coarse π → 0 ≤ r → r ≤ 2 → Mild M π K r f →
      |M.rootTest t (W.kernelTest f) Q-M.bpValue t (emp Q) (W.kernelTest f)| ≤
        ε*(inner₂ M π (emp Q)+r^2)+B*Side.postBudget M t b Q := by
  have hb₀ : 0 < b := hd.trans_le hb
  have hu (a i : L) := (hw a i).2
  let c := spread d b
  have hc : 0 ≤ c := zero_le_one.trans (spread_one hd hb hb')
  let E := Real.exp (T*(2*c))
  have hE : 0 < E := Real.exp_pos _
  let Θ := 36*K+18*K^2/(ε/E)
  have hΘ : 0 ≤ Θ := by unfold Θ;positivity
  refine ⟨Real.exp (T*(4*b^2/d))*(Θ*((ρ*Real.exp (-(T*b)))⁻¹*4)),by positivity,?_⟩
  intro n _ t r Q Y _ W f sm ht hT hW hr hr₂ hf
  have hB : 0 ≤ Side.postBudget M t b Q := by
    unfold Side.postBudget Side.pointBudget SBM.quadraticCost SBM.listScale
    exact Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (add_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sq_nonneg _) (expect_nonneg _ fun _ => sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (expect_nonneg _ fun _ => expect_nonneg _ fun _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  let g := W.kernelTest (scaleFn M π r)
  have hg : |M.bpValue t (emp Q) g| ≤ E*(inner₂ M π (emp Q)+r^2) := by
    have h := tame_star he hd hb hb' hw ht.le hW (emp Q) (f := scaleFn M π r)
      (sq_nonneg r) le_rfl zero_le_one (fun x => by
        change |rough M π x^2+r^2| ≤ _
        rw [abs_of_nonneg (by positivity)]
        linarith)
    have hm := inner₂_nonneg M π (emp Q)
    have h₁ : Real.exp (t*(2*c)) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (by positivity))
    calc
      _ ≤ _ := h
      _ = Real.exp (t*(2*c))*(inner₂ M π (emp Q)+r^2) := by unfold c;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  let X := Θ*((ρ*Real.exp (-(t*b)))⁻¹*4)*Side.postBudget M t b Q
  have s₁ := M.root_series sm hu ht.le (W.kernelTest f) Q
  have s₂ := (M.bpValue_sum ht.le (emp Q) g).mul_left (ε/E)
  have s₃ := majorant_sum t 1 (4*b^2/d) X
  rw [mul_one] at s₃
  have hh := sum_bound s₁ (s₂.add s₃) fun k => ?_
  · apply hh.trans
    have h₁ : ε/E*M.bpValue t (emp Q) g ≤ ε*(inner₂ M π (emp Q)+r^2) := by
      calc
        _ ≤ ε/E*(E*(inner₂ M π (emp Q)+r^2)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hg) (by positivity)
        _ = _ := by field_simp
    have h₂ : Real.exp (t*(4*b^2/d)) ≤ Real.exp (T*(4*b^2/d)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (by positivity))
    have h₃ : (ρ*Real.exp (-(t*b)))⁻¹ ≤ (ρ*Real.exp (-(T*b)))⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hρ.le
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hT hb₀.le))
    have h₄ : Real.exp (t*(4*b^2/d))*X ≤ Real.exp (T*(4*b^2/d))*
        (Θ*((ρ*Real.exp (-(T*b)))⁻¹*4))*Side.postBudget M t b Q := by
      unfold X
      rw [mul_assoc (Real.exp (T*(4*b^2/d)))]
      apply mul_le_mul h₂ _ (by positivity) (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (by norm_num)) hΘ
    exact add_le_add h₁ h₄
  · rw [abs_mul,abs_of_nonneg (pois_nonneg ht.le k),one_pow,mul_one]
    have hk : |M.rootTerm t (W.kernelTest f) k Q| ≤
        ε/E*(∫ v, M.test t g v ∂draws (emp Q) k)+(4*b^2/d)^k*(Real.exp t*X) := by
      rw [draw_sites Q k (M.test_cont t g.continuous)]
      unfold SBM.rootTerm
      apply (abs_expect_sum (positions n k) _).trans
      let F := ρ*Real.exp (-(t*b))*d^k
      have hF : 0 < F := by positivity
      have hz (z : Fin k → Fin n) : |M.listMass t Q z*W.kernelTest f (M.newRoot t Q (neighbors z))-
          M.test t (W.kernelTest f) (kids Q z)| ≤ ε/E*M.test t g (kids Q z)+
            Θ*(F⁻¹*∑ a, (M.listed t a Q z-M.star t a (kids Q z))^2) := by
        have h₀ (a : L) : 0 < (M.root t (kids Q z)).val a :=
          div_pos (M.star_pos _ _ _) (M.mass_pos _ _)
        have h₁ := marked_gap W hK hr hr₂ (div_pos hε hE) hf (m := M.listMass t Q z)
          (M.mass_pos t (kids Q z)) (M.newRoot t Q (neighbors z)) (M.root t (kids Q z)) h₀
        simp only [M.root_weight] at h₁
        apply h₁.trans
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ hΘ
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [M.mass_type sm hu Q z a,div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hF
          (Side.star_floor M ht.le hd hw hp a (kids Q z))) (sq_nonneg _)
      apply (expect_mono _ hz).trans
      rw [expect_add,expect_mul_left,expect_mul_left,expect_mul_left,expect_fintype_sum]
      apply add_le_add le_rfl
      have hs : ∑ a, (positions n k).expect (fun z =>
          (M.listed t a Q z-M.star t a (kids Q z))^2) ≤
          4*(4*b^2)^k*Side.postBudget M t b Q := by
        unfold Side.postBudget
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => (M.joint_square sm hu a k Q).trans_eq
          (by unfold Side.pointBudget;ring)
      calc
        _ ≤ Θ*(F⁻¹*(4*(4*b^2)^k*Side.postBudget M t b Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hΘ
        _ = (4*b^2/d)^k*X := by
          unfold F X
          rw [div_pow,mul_inv (ρ*Real.exp (-(t*b)))]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp ht.le)
    calc
      _ ≤ pois t k*(ε/E*(∫ v, M.test t g v ∂draws (emp Q) k)+
          (4*b^2/d)^k*(Real.exp t*X)) := mul_le_mul_of_nonneg_left hk (pois_nonneg ht.le k)
      _ = _ := by ring

end Inside
end Visibility

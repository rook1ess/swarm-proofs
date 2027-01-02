module
public import Visibility.RateQuad

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The value of a linear or quadratic function of the hidden part at a new vertex.
To leading order exactly one child is hidden. For quadratic functions the next
term is controlled by linear functions of the hidden part, averaged over the law.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b K : ℝ}

theorem form_right (A h : L → ℝ) (P T : L → L → ℝ) :
    form A (fun e => ∑ c, h c*P c e) T = ∑ c, h c*form A (P c) T := by
  unfold form
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ a, ∑ c, ∑ e, A a*(h c*P c e)*T a e :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, A a*(h c*P c e)*T a e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun e _ => by ring

theorem form_left (B h : L → ℝ) (P T : L → L → ℝ) :
    form (fun a => ∑ c, h c*P c a) B T = ∑ c, h c*form (P c) B T := by
  unfold form
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ a, ∑ c, ∑ e, h c*P c a*B e*T a e :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, h c*P c a*B e*T a e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun e _ => by ring

theorem form_expand (h g : L → ℝ) (P R T : L → L → ℝ) :
    form (fun a => ∑ c, h c*P c a) (fun e => ∑ f, g f*R f e) T =
      form h g fun c f => form (P c) (R f) T := by
  rw [form_left]
  unfold form
  refine Finset.sum_congr rfl fun c _ => ?_
  have h₁ := form_right (P c) g R T
  unfold form at h₁
  rw [h₁,Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem form_cont {X : Type*} [TopologicalSpace X] {A B : X → L → ℝ} {T : X → L → L → ℝ}
    (hA : ∀ a, Continuous fun x => A x a) (hB : ∀ a, Continuous fun x => B x a)
    (hT : ∀ a e, Continuous fun x => T x a e) : Continuous fun x => form (A x) (B x) (T x) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun e _ =>
    ((hA a).mul (hB e)).mul (hT a e)

/-- The value with one hidden child, as a quadratic function of the child. -/
def coef₂ (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) (c e : L) : ℝ :=
  form (pull M π (blur M π x).val c) (pull M π (blur M π x).val e) (theta M φ (blur M π x) v)

theorem coef₂_cont (φ : L → L → C(Msg L,ℝ)) (c e : L) :
    Continuous fun z : Msg L × Msg L => coef₂ M π φ z.1 z.2 c e := by
  have hp : Continuous fun z : Msg L × Msg L => ((blur M π z.1,z.2) : Msg L × Msg L) :=
    ((blur_cont M π).comp continuous_fst).prodMk continuous_snd
  exact form_cont (fun a => (pull_cont c a).comp continuous_fst)
    (fun a => (pull_cont e a).comp continuous_fst) (fun a e => (theta_cont φ a e).comp hp)

theorem quad_child (he : M.Equitable π) (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) :
    M.link (blur M π x) v*quad M π φ (attach M (blur M π x) v) =
      form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v) := by
  have h : mix M π (blur M π x).val v.val =
      fun a => ∑ c, hide M π v.val c*pull M π (blur M π x).val c a := by
    funext a
    rw [mix_child he,mix_pull]
  rw [quad_insert,h,form_expand]
  rfl

theorem coef₂_abs (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x v : Msg L) (c e : L) :
    |coef₂ M π φ x v c e| ≤ 2*b*(2*b)*(K/d) :=
  two_sum (pull_unit (π := π) hw _ c) (pull_unit (π := π) hw _ e)
    (theta_abs hd hw hK h _ v) (by positivity)

theorem coef₂_near (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x y v w : Msg L) (c e : L) :
    |coef₂ M π φ x v c e-coef₂ M π φ y w c e| ≤
      (8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*(distance₁ x y+distance₁ v w) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hx := dist_nonneg' x y
  have hv := dist_nonneg' v w
  have h₁ := form_near (pull_unit (π := π) hw (blur M π x) e) (pull_unit (π := π) hw
    (blur M π y) c) (pull_unit (π := π) hw (blur M π y) e) (pull_near (π := π) hw x y c)
    (pull_near (π := π) hw x y e) (theta_abs hd hw hK h (blur M π x) v)
    (fun a e => (theta_near hd hw hK h (blur M π x) (blur M π y) v w a e).trans
      (mul_le_mul_of_nonneg_left (add_le_add (blur_dist M π x y) le_rfl) (by positivity)))
    (by positivity : 0 ≤ K/d) (by positivity : 0 ≤ 3*b*K/d^2*(distance₁ x y+distance₁ v w))
  apply h₁.trans
  have h₂ : 0 ≤ 8*b^2*(K/d)*distance₁ v w := by positivity
  linarith

/-- A visible vertex with one hidden child. -/
def quadPair (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) : PairTest L :=
  ⟨fun z : Msg L × Msg L => form (hide M π z.2.val) (hide M π z.2.val) (coef₂ M π φ z.1 z.2),
    form_cont (fun a => (hide_cont a).comp continuous_snd)
      (fun a => (hide_cont a).comp continuous_snd) (fun a e => coef₂_cont φ a e)⟩

/-- The mean over the hidden child, as a function of the visible vertex. -/
def quadMean (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) (μ : Law L) :
    C(Msg L,ℝ) := partialMap (action μ) (quadPair M π φ)

theorem quadMean_apply (φ : L → L → C(Msg L,ℝ)) (μ : Law L) (x : Msg L) :
    quadMean M π φ μ x =
      ∫ v, form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v) ∂μ.toMeasure := rfl

theorem quadChild_cont (φ : L → L → C(Msg L,ℝ)) (x : Msg L) :
    Continuous fun v : Msg L => form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v) :=
  ((quadPair M π φ).curry x).continuous

theorem quadMean_soft (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (μ : Law L) :
    Soft ((8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*inner₂ M π μ) (quadMean M π φ μ) := by
  constructor
  · intro x
    obtain ⟨c,-⟩ := SBM.some_pos x
    have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
    rw [quadMean_apply]
    have hh := rough_integral (M := M) (π := π) μ (quadChild_cont φ x) (r := 0)
      (s := 8*b^2*(K/d)+4*b^2*(3*b*K/d^2)) (fun v => by
        have h₁ := two_sum (hide_rough (M := M) (π := π) v).le
          (hide_rough (M := M) (π := π) v).le (coef₂_abs (π := π) hd hw hK h x v) (by positivity)
        have h₂ : 0 ≤ (4*b^2*(K/d)+4*b^2*(3*b*K/d^2))*rough M π v^2 := by positivity
        have h₃ : 0*rough M π v+(8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*rough M π v^2 =
          rough M π v*rough M π v*(2*b*(2*b)*(K/d))+
            (4*b^2*(K/d)+4*b^2*(3*b*K/d^2))*rough M π v^2 := by ring
        rw [h₃]
        exact h₁.trans (le_add_of_nonneg_right h₂))
    exact hh.trans_eq (by ring)
  · intro x y
    obtain ⟨c,-⟩ := SBM.some_pos x
    have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
    have hx := dist_nonneg' x y
    rw [quadMean_apply,quadMean_apply,← integral_sub (compact_int (quadChild_cont φ x))
      (compact_int (quadChild_cont φ y))]
    have hh := rough_integral (M := M) (π := π) μ (f := fun v =>
        form (hide M π v.val) (hide M π v.val) (coef₂ M π φ x v)-
          form (hide M π v.val) (hide M π v.val) (coef₂ M π φ y v))
      ((quadChild_cont φ x).sub (quadChild_cont φ y)) (r := 0)
      (s := (8*b^2*(K/d)+4*b^2*(3*b*K/d^2))*distance₁ x y) (fun v => by
        have h₁ := two_sum (hide_rough (M := M) (π := π) v).le
          (hide_rough (M := M) (π := π) v).le (fun c e => coef₂_near (π := π) hd hw hK h x y v v c e)
          (by rw [dist_self',add_zero];positivity)
        rw [dist_self',add_zero] at h₁
        unfold form
        simp only [← Finset.sum_sub_distrib,← mul_sub]
        exact h₁.trans_eq (by ring))
    exact hh.trans_eq (by ring)

/-! ### The mixed term -/

/-- A bound for linear functions with coefficients of size one scales. -/
theorem lin_scale {μ : Law L} {R : ℝ}
    (hR : ∀ ψ : L → C(Msg L,ℝ), (∀ c, Soft 1 (ψ c)) → |∫ u, lin M π ψ u ∂μ.toMeasure| ≤ R)
    {S : ℝ} (hS : 0 ≤ S) {ψ : L → C(Msg L,ℝ)} (h : ∀ c, Soft S (ψ c)) :
    |∫ u, lin M π ψ u ∂μ.toMeasure| ≤ S*R := by
  rcases hS.eq_or_lt with h₀ | h₀
  · subst h₀
    have hz (u : Msg L) : lin M π ψ u = 0 := by
      have := lin_abs (M := M) (π := π) le_rfl h u
      rw [zero_mul] at this
      exact abs_nonpos_iff.mp this
    simp [hz]
  · have hs : ∀ c, Soft 1 (S⁻¹ • ψ c) := fun c => by
      constructor
      · intro u
        rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos h₀,
          inv_mul_le_iff₀ h₀,mul_one]
        exact (h c).1 u
      · intro u v
        rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
          abs_mul,abs_inv,abs_of_pos h₀,inv_mul_le_iff₀ h₀,one_mul]
        exact (h c).2 u v
    have hl (u : Msg L) : lin M π ψ u = S*lin M π (fun c => S⁻¹ • ψ c) u := by
      rw [lin_apply,lin_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ContinuousMap.smul_apply,smul_eq_mul]
      field_simp
    simp only [hl]
    rw [integral_const_mul,abs_mul,abs_of_pos h₀]
    exact mul_le_mul_of_nonneg_left (hR _ hs) h₀.le

theorem mixed_cont (φ : L → L → C(Msg L,ℝ)) (x : Msg L) (c : L) : Continuous fun v : Msg L =>
    form (mix M π x.val (blur M π v).val) (pull M π (blur M π x).val c)
      (theta M φ (blur M π x) (blur M π v))+
    form (pull M π (blur M π x).val c) (mix M π x.val (blur M π v).val)
      (theta M φ (blur M π x) (blur M π v)) := by
  have h₁ (a : L) : Continuous fun v : Msg L => mix M π x.val (blur M π v).val a := by
    simp only [mix_pull]
    exact continuous_finsetSum _ fun c _ =>
      ((coord_cont c).comp (blur_cont M π)).mul continuous_const
  have hp : Continuous fun v : Msg L => ((blur M π x,blur M π v) : Msg L × Msg L) :=
    continuous_const.prodMk (blur_cont M π)
  have h₂ (a e : L) : Continuous fun v : Msg L => theta M φ (blur M π x) (blur M π v) a e :=
    (theta_cont (M := M) φ a e).comp hp
  have t₁ := form_cont (A := fun v => mix M π x.val (blur M π v).val)
    (B := fun _ => pull M π (blur M π x).val c)
    (T := fun v => theta M φ (blur M π x) (blur M π v)) h₁ (fun _ => continuous_const) h₂
  have t₂ := form_cont (A := fun _ => pull M π (blur M π x).val c)
    (B := fun v => mix M π x.val (blur M π v).val)
    (T := fun v => theta M φ (blur M π x) (blur M π v)) (fun _ => continuous_const) h₁ h₂
  exact t₁.add t₂

/-- The mixed term as a linear function of the hidden part of the child. -/
def mixed (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) (x : Msg L) (c : L) :
    C(Msg L,ℝ) := ⟨_,mixed_cont (M := M) (π := π) φ x c⟩

theorem mixed_apply (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) (c : L) : mixed M π φ x c v =
    form (mix M π x.val (blur M π v).val) (pull M π (blur M π x).val c)
      (theta M φ (blur M π x) (blur M π v))+
    form (pull M π (blur M π x).val c) (mix M π x.val (blur M π v).val)
      (theta M φ (blur M π x) (blur M π v)) := rfl

theorem cross_lin (he : M.Equitable π) (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) :
    cross M π φ x v = lin M π (mixed M π φ x) v := by
  have h : mix M π (blur M π x).val v.val =
      fun a => ∑ c, hide M π v.val c*pull M π (blur M π x).val c a := by
    funext a
    rw [mix_child he,mix_pull]
  rw [cross,h,form_right,form_left,← Finset.sum_add_distrib,lin_apply]
  exact Finset.sum_congr rfl fun c _ => (mul_add _ _ _).symm

theorem mixed_soft (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x : Msg L) (c : L) :
    Soft (8*b^2*(3*b*K/d^2+K/d)*rough M π x) (mixed M π φ x c) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hr := rough_nonneg M π x
  have hp := pull_unit (π := π) hw (blur M π x) c
  have hKd : 0 ≤ K/d := by positivity
  constructor
  · intro v
    rw [mixed_apply]
    have hα := vertex_abs he hw x v
    have ht := theta_abs hd hw hK h (blur M π x) (blur M π v)
    have h₁ := (abs_add_le _ _).trans (add_le_add (two_sum hα hp ht hKd) (two_sum hp hα ht hKd))
    refine h₁.trans ?_
    have h₂ : 0 ≤ 8*b^2*(3*b*K/d^2)*rough M π x := by positivity
    linarith
  · intro v w
    have hD := dist_nonneg' v w
    have hα := vertex_abs he hw x v
    have hα' := vertex_abs he hw x w
    have hδ : ∑ a, |mix M π x.val (blur M π v).val a-mix M π x.val (blur M π w).val a| ≤
        2*b*(rough M π x*distance₁ v w) := by
      have h₁ (a : L) : mix M π x.val (blur M π v).val a-mix M π x.val (blur M π w).val a =
          mix M π (hide M π x.val) (fun i => (blur M π v).val i-(blur M π w).val i) a := by
        rw [mix_vertex he,mix_vertex he,mix_right]
      simp only [h₁]
      apply (mix_abs hw _ _).trans
      rw [hide_rough]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (blur_dist M π v w) hr)
        (by positivity)
    have hz : ∑ a, |pull M π (blur M π x).val c a-pull M π (blur M π x).val c a| ≤ 0 := by simp
    have ht := theta_abs hd hw hK h (blur M π x) (blur M π v)
    have hη (a e : L) : |theta M φ (blur M π x) (blur M π v) a e-
        theta M φ (blur M π x) (blur M π w) a e| ≤ 3*b*K/d^2*distance₁ v w := by
      apply (theta_near hd hw hK h (blur M π x) (blur M π x) (blur M π v) (blur M π w) a e).trans
      rw [dist_self',zero_add]
      exact mul_le_mul_of_nonneg_left (blur_dist M π v w) (by positivity)
    have h₁ := form_near hp hα' hp hδ hz ht hη hKd (by positivity)
    have h₂ := form_near hα hp hα' hz hδ ht hη hKd (by positivity)
    have he' (p q p' q' : ℝ) : p+q-(p'+q') = p-p'+(q-q') := by ring
    rw [mixed_apply,mixed_apply,he']
    refine ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans (le_of_eq ?_)
    ring

end Inside
end Visibility

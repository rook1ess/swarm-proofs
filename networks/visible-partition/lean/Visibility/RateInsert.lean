module
public import Visibility.RateMix

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Functions that are linear or quadratic in the hidden part of a message, and the
value of such a function at a vertex whose star has one hidden child.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b K : ℝ}

/-- A bound that is also a Lipschitz constant. -/
def Soft (K : ℝ) (f : Msg L → ℝ) : Prop :=
  (∀ u, |f u| ≤ K) ∧ ∀ u v, |f u-f v| ≤ K*distance₁ u v

omit [Fintype C] [DecidableEq C] in
theorem lip_cont {f : Msg L → ℝ} {K : ℝ} (h : ∀ u v, |f u-f v| ≤ K*distance₁ u v) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun u : Msg L => K*distance₁ u x :=
    continuous_const.mul (dist_cont.comp (continuous_id.prodMk continuous_const))
  have h₀ : Tendsto (fun u : Msg L => K*distance₁ u x) (𝓝 x) (𝓝 0) := by
    have hh := hc.tendsto x
    rwa [dist_self',mul_zero] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun u => by rw [Real.dist_eq];exact h u x) h₀

theorem hide_cont (a : L) : Continuous fun u : Msg L => hide M π u.val a :=
  (coord_cont a).sub ((coord_cont a).comp (blur_cont M π))

theorem hide_lip (u v : Msg L) :
    ∑ a, |hide M π u.val a-hide M π v.val a| ≤ 2*distance₁ u v := by
  simp only [← hide_sub]
  exact hide_abs M π _

theorem pull_near (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x y : Msg L) (c : L) :
    ∑ a, |pull M π (blur M π x).val c a-pull M π (blur M π y).val c a| ≤
      2*b*distance₁ x y := by
  simp only [← pull_sub]
  apply (pull_abs hw _ c).trans
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  exact mul_le_mul_of_nonneg_left (blur_dist M π x y) (by positivity)

theorem pull_unit (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x : Msg L) (c : L) :
    ∑ a, |pull M π x.val c a| ≤ 2*b :=
  (pull_abs hw _ c).trans_eq (by rw [msg_abs,mul_one])

theorem pull_cont (c a : L) : Continuous fun x : Msg L => pull M π (blur M π x).val c a := by
  unfold pull hide
  have h (i : L) : Continuous fun x : Msg L => (blur M π x).val i*M.kernel i c :=
    ((coord_cont i).comp (blur_cont M π)).mul continuous_const
  refine (h a).sub (continuous_const.mul (Continuous.div_const ?_ _))
  apply continuous_finsetSum
  intro i _
  split
  · exact h i
  · exact continuous_const

/-! ### Linear functions -/

/-- A linear function of the hidden part, with coefficients that vary with the message. -/
def lin (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  ⟨fun u => ∑ a, hide M π u.val a*ψ a u,
    continuous_finsetSum _ fun a _ => (hide_cont a).mul (ψ a).continuous⟩

theorem lin_apply (ψ : L → C(Msg L,ℝ)) (u : Msg L) :
    lin M π ψ u = ∑ a, hide M π u.val a*ψ a u := rfl

theorem lin_class (ψ : L → C(Msg L,ℝ)) {u : Msg L} (h : blur M π u = u) : lin M π ψ u = 0 := by
  rw [lin_apply]
  exact Finset.sum_eq_zero fun a _ => by rw [hide_msg,h,sub_self,zero_mul]

theorem lin_abs {ψ : L → C(Msg L,ℝ)} (hK : 0 ≤ K) (h : ∀ a, Soft K (ψ a)) (u : Msg L) :
    |lin M π ψ u| ≤ K*rough M π u := by
  rw [lin_apply,mul_comm K]
  exact one_sum (hide_rough u).le (fun a => (h a).1 u) hK

theorem lin_lip {ψ : L → C(Msg L,ℝ)} (hK : 0 ≤ K) (h : ∀ a, Soft K (ψ a)) (u v : Msg L) :
    |lin M π ψ u-lin M π ψ v| ≤ 4*K*distance₁ u v := by
  have hD := dist_nonneg' u v
  rw [lin_apply,lin_apply,← Finset.sum_sub_distrib]
  have he (a : L) : hide M π u.val a*ψ a u-hide M π v.val a*ψ a v =
      (hide M π u.val a-hide M π v.val a)*ψ a u+hide M π v.val a*(ψ a u-ψ a v) := by ring
  simp only [he]
  rw [Finset.sum_add_distrib]
  apply (abs_add_le _ _).trans
  have h₁ := one_sum (hide_lip (M := M) (π := π) u v) (fun a => (h a).1 u) hK
  have h₂ := one_sum ((hide_rough (M := M) (π := π) v).le.trans (rough_le M π v))
    (fun a => (h a).2 u v) (by positivity)
  linarith

/-- The value with one hidden child, as a linear function of the child. -/
def coef (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) (c : L) (x v : Msg L) : ℝ :=
  ∑ a, pull M π (blur M π x).val c a*ψ a (attach M (blur M π x) v)

theorem coef_cont (ψ : L → C(Msg L,ℝ)) (c : L) :
    Continuous fun z : Msg L × Msg L => coef M π ψ c z.1 z.2 :=
  continuous_finsetSum _ fun a _ => ((pull_cont c a).comp continuous_fst).mul
    ((ψ a).continuous.comp ((attach_cont M).comp
      (((blur_cont M π).comp continuous_fst).prodMk continuous_snd)))

theorem lin_child (he : M.Equitable π) (ψ : L → C(Msg L,ℝ)) (x v : Msg L) :
    M.link (blur M π x) v*lin M π ψ (attach M (blur M π x) v) =
      ∑ c, hide M π v.val c*coef M π ψ c x v := by
  rw [lin_apply,Finset.mul_sum]
  simp only [← mul_assoc,← mix_link,coef,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [mix_child he,mix_pull,Finset.sum_mul]

theorem coef_abs (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (c : L) (x v : Msg L) :
    |coef M π ψ c x v| ≤ 2*b*K :=
  one_sum (pull_unit (π := π) hw _ c) (fun a => (h a).1 _) hK

theorem coef_near (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (c : L) (x y v w : Msg L) :
    |coef M π ψ c x v-coef M π ψ c y w| ≤
      (2*b+4*b^2/d)*K*(distance₁ x y+distance₁ v w) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hx := dist_nonneg' x y
  have hv := dist_nonneg' v w
  unfold coef
  rw [← Finset.sum_sub_distrib]
  have he (a : L) : pull M π (blur M π x).val c a*ψ a (attach M (blur M π x) v)-
      pull M π (blur M π y).val c a*ψ a (attach M (blur M π y) w) =
      (pull M π (blur M π x).val c a-pull M π (blur M π y).val c a)*
        ψ a (attach M (blur M π x) v)+pull M π (blur M π y).val c a*
        (ψ a (attach M (blur M π x) v)-ψ a (attach M (blur M π y) w)) := by ring
  simp only [he]
  rw [Finset.sum_add_distrib]
  apply (abs_add_le _ _).trans
  have h₁ := one_sum (pull_near (π := π) hw x y c)
    (fun a => (h a).1 (attach M (blur M π x) v)) hK
  have h₃ : distance₁ (attach M (blur M π x) v) (attach M (blur M π y) w) ≤
      2*b/d*(distance₁ x y+distance₁ v w) :=
    (attach_near M hd hw _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (blur_dist M π x y) le_rfl) (by positivity))
  have h₂ := one_sum (pull_unit (π := π) hw (blur M π y) c)
    (fun a => ((h a).2 (attach M (blur M π x) v) (attach M (blur M π y) w)).trans
      (mul_le_mul_of_nonneg_left h₃ hK)) (by positivity)
  have h₄ : 2*b*distance₁ x y*K ≤ 2*b*(distance₁ x y+distance₁ v w)*K := by
    apply mul_le_mul_of_nonneg_right _ hK
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 2*b*(distance₁ x y+distance₁ v w)*K+
        2*b*(K*(2*b/d*(distance₁ x y+distance₁ v w))) := add_le_add (h₁.trans h₄) h₂
    _ = _ := by ring

/-- The mixed part is of second order. -/
theorem lin_mixed (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (x v : Msg L) :
    |M.link x v*lin M π ψ (attach M x v)-
        M.link x (blur M π v)*lin M π ψ (attach M x (blur M π v))-
        M.link (blur M π x) v*lin M π ψ (attach M (blur M π x) v)| ≤
      (2*b+8*b^2/d)*K*(rough M π x*rough M π v) := by
  obtain ⟨c,-⟩ := SBM.some_pos x
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hx := rough_nonneg M π x
  have hv := rough_nonneg M π v
  simp only [lin_apply,Finset.mul_sum,← mul_assoc,← mix_link]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have hs (a : L) : mix M π x.val v.val a*ψ a (attach M x v)-
      mix M π x.val (blur M π v).val a*ψ a (attach M x (blur M π v))-
      mix M π (blur M π x).val v.val a*ψ a (attach M (blur M π x) v) =
      mix M π x.val (blur M π v).val a*(ψ a (attach M x v)-ψ a (attach M x (blur M π v)))+
      mix M π (blur M π x).val v.val a*(ψ a (attach M x v)-ψ a (attach M (blur M π x) v))+
      mix M π (hide M π x.val) (hide M π v.val) a*ψ a (attach M x v) := by
    rw [mix_split he]
    ring
  simp only [hs]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have n₁ : distance₁ (attach M x v) (attach M x (blur M π v)) ≤ 2*b/d*rough M π v := by
    have h₁ := attach_near M hd hw x x v (blur M π v)
    rwa [dist_self',zero_add] at h₁
  have n₂ : distance₁ (attach M x v) (attach M (blur M π x) v) ≤ 2*b/d*rough M π x := by
    have h₁ := attach_near M hd hw x (blur M π x) v v
    rwa [dist_self',add_zero] at h₁
  have h₁ := one_sum (vertex_abs he hw x v) (fun a => ((h a).2 (attach M x v)
    (attach M x (blur M π v))).trans (mul_le_mul_of_nonneg_left n₁ hK)) (by positivity)
  have h₂ := one_sum (child_abs he hw x v) (fun a => ((h a).2 (attach M x v)
    (attach M (blur M π x) v)).trans (mul_le_mul_of_nonneg_left n₂ hK)) (by positivity)
  have h₃ := one_sum (both_abs (π := π) hw x v) (fun a => (h a).1 (attach M x v)) hK
  apply (abs_add_three _ _ _).trans
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
  ring

/-- A visible vertex with one hidden child. -/
def linPair (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) : PairTest L :=
  ⟨fun z : Msg L × Msg L => ∑ c, hide M π z.2.val c*coef M π ψ c z.1 z.2,
    continuous_finsetSum _ fun c _ => ((hide_cont c).comp continuous_snd).mul (coef_cont ψ c)⟩

/-- The mean over the hidden child, as a function of the visible vertex. -/
def linMean (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) (μ : Law L) : C(Msg L,ℝ) :=
  partialMap (action μ) (linPair M π ψ)

theorem linMean_apply (ψ : L → C(Msg L,ℝ)) (μ : Law L) (x : Msg L) :
    linMean M π ψ μ x = ∫ v, ∑ c, hide M π v.val c*coef M π ψ c x v ∂μ.toMeasure := rfl

theorem child_cont (ψ : L → C(Msg L,ℝ)) (x : Msg L) :
    Continuous fun v : Msg L => ∑ c, hide M π v.val c*coef M π ψ c x v :=
  ((linPair M π ψ).curry x).continuous

/-- Integrate a bound by the size of the hidden part. -/
theorem rough_integral (μ : Law L) {f : Msg L → ℝ} (hf : Continuous f) {r s : ℝ}
    (h : ∀ v, |f v| ≤ r*rough M π v+s*rough M π v^2) :
    |∫ v, f v ∂μ.toMeasure| ≤ r*inner M π μ+s*inner₂ M π μ := by
  have hr := rough_cont M π
  have hc : Continuous fun v => 0+r*rough M π v+s*rough M π v^2 :=
    (continuous_const.add (continuous_const.mul hr)).add (continuous_const.mul (hr.pow 2))
  have hh := (norm_integral_le_integral_norm (μ := μ.toMeasure) f).trans (integral_mono
    (compact_int hf.norm) (compact_int hc) (fun v => (h v).trans_eq (by rw [zero_add])))
  rw [Real.norm_eq_abs,inner_poly,zero_add] at hh
  exact hh

theorem linMean_soft (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a)) (μ : Law L) :
    Soft ((2*b+4*b^2/d)*K*inner M π μ) (linMean M π ψ μ) := by
  constructor
  · intro x
    obtain ⟨c,-⟩ := SBM.some_pos x
    have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
    rw [linMean_apply]
    have hh := rough_integral (M := M) (π := π) μ (child_cont ψ x) (r := (2*b+4*b^2/d)*K)
      (s := 0) (fun v => by
        have h₁ := one_sum (hide_rough (M := M) (π := π) v).le
          (fun c => coef_abs (π := π) hw hK h c x v) (by positivity)
        have h₂ : 0 ≤ 4*b^2/d*K*rough M π v :=
          mul_nonneg (by positivity) (rough_nonneg M π v)
        have h₃ : (2*b+4*b^2/d)*K*rough M π v+0*rough M π v^2 =
          rough M π v*(2*b*K)+4*b^2/d*K*rough M π v := by ring
        rw [h₃]
        exact h₁.trans (le_add_of_nonneg_right h₂))
    exact hh.trans_eq (by ring)
  · intro x y
    obtain ⟨c,-⟩ := SBM.some_pos x
    have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
    have hx := dist_nonneg' x y
    rw [linMean_apply,linMean_apply,← integral_sub (compact_int (child_cont ψ x))
      (compact_int (child_cont ψ y))]
    have hh := rough_integral (M := M) (π := π) μ (f := fun v =>
        (∑ c, hide M π v.val c*coef M π ψ c x v)-∑ c, hide M π v.val c*coef M π ψ c y v)
      ((child_cont ψ x).sub (child_cont ψ y))
      (r := (2*b+4*b^2/d)*K*distance₁ x y) (s := 0) (fun v => by
        rw [← Finset.sum_sub_distrib]
        simp only [← mul_sub]
        have h₁ := one_sum (hide_rough (M := M) (π := π) v).le
          (fun c => coef_near (π := π) hd hw hK h c x y v v)
          (mul_nonneg (by positivity) (add_nonneg hx (dist_nonneg' v v)))
        rw [dist_self',add_zero] at h₁
        exact h₁.trans_eq (by ring))
    exact hh.trans_eq (by ring)

/-- A soft function changes little when the child is replaced by its class version. -/
theorem soft_child (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {f : C(Msg L,ℝ)} (h : Soft K f) (x v w : Msg L) :
    |M.link x v*f (attach M x v)-M.link x w*f (attach M x w)| ≤ 3*b*K*distance₁ v w := by
  have hn : ‖f‖ ≤ K := (f.norm_le hK).mpr h.1
  have h₁ := test_gap f hK (fun u v => by simpa using h.2 u v : ∀ u v, |f u-f v| ≤
    0+K*distance₁ u v) (M.link x v) (M.link x w) (M.link_pos x w).le (attach M x v) (attach M x w)
  have h₂ := joint_near M hw x x v w
  rw [dist_self',zero_add] at h₂
  rw [zero_mul,add_zero] at h₁
  apply h₁.trans
  have h₃ : 0 ≤ b*distance₁ v w := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h₂
  calc
    _ ≤ (K+2*K)*(b*distance₁ v w) := mul_le_mul (by linarith) h₂
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem soft_tame (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {f : C(Msg L,ℝ)} (h : Soft K f) (μ : Law L) :
    Tame M π (grow M μ f-grow M (blurLaw M π μ) f) (3*b*K*inner M π μ) 0 0 := by
  intro x
  rw [ContinuousMap.sub_apply,grow_blur,grow_apply]
  have hc : Continuous fun v => M.link x (blur M π v)*f (attach M x (blur M π v)) :=
    (action_cont M f x).comp (blur_cont M π)
  rw [← integral_sub (compact_int (action_cont M f x)) (compact_int hc)]
  have hh := rough_integral (M := M) (π := π) μ (f := fun v => M.link x v*f (attach M x v)-
      M.link x (blur M π v)*f (attach M x (blur M π v))) ((action_cont M f x).sub hc)
    (r := 3*b*K) (s := 0) (fun v => by
      rw [zero_mul,add_zero]
      exact soft_child hw hK h x v (blur M π v))
  simpa using hh

end Inside
end Visibility

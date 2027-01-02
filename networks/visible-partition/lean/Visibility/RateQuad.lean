module
public import Visibility.RateInsert

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Quadratic functions of the hidden part. A star with two hidden children adds a
mixed term, which is a linear function of the hidden part of either child.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b K : ℝ}

/-- A double sum with a kernel. -/
def form (A B : L → ℝ) (T : L → L → ℝ) : ℝ := ∑ a, ∑ e, A a*B e*T a e

theorem form_near {A A' B B' : L → ℝ} {T T' : L → L → ℝ} {α β δ ε τ η : ℝ}
    (hB : ∑ a, |B a| ≤ β) (hA' : ∑ a, |A' a| ≤ α) (hB' : ∑ a, |B' a| ≤ β)
    (h₁ : ∑ a, |A a-A' a| ≤ δ) (h₂ : ∑ a, |B a-B' a| ≤ ε) (hT : ∀ a e, |T a e| ≤ τ)
    (hT' : ∀ a e, |T a e-T' a e| ≤ η) (hτ : 0 ≤ τ) (hη : 0 ≤ η) :
    |form A B T-form A' B' T'| ≤ δ*β*τ+α*ε*τ+α*β*η := by
  have he : form A B T-form A' B' T' = form (fun a => A a-A' a) B T+
      form A' (fun a => B a-B' a) T+form A' B' (fun a e => T a e-T' a e) := by
    unfold form
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
  rw [he]
  apply (abs_add_three _ _ _).trans
  exact add_le_add (add_le_add (two_sum h₁ hB hT hτ) (two_sum hA' h₂ hT hτ))
    (two_sum hA' hB' hT' hη)

theorem form_split {α β γ s : L → ℝ} (T T₁ T₂ T₃ : L → L → ℝ)
    (h : ∀ a, s a = α a+β a+γ a) :
    form s s T-form α α T₁-form β β T₂-(form α β T₃+form β α T₃) =
      form α α (fun a e => T a e-T₁ a e)+form β β (fun a e => T a e-T₂ a e)+
      (form α β (fun a e => T a e-T₃ a e)+form β α (fun a e => T a e-T₃ a e))+
      (form γ s T+(form α γ T+form β γ T)) := by
  unfold form
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  rw [h a,h e]
  ring

/-- The coefficient of a quadratic function after one insertion. -/
def theta (M : SBM L) (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) (a e : L) : ℝ :=
  φ a e (attach M x v)/M.link x v

theorem theta_cont (φ : L → L → C(Msg L,ℝ)) (a e : L) :
    Continuous fun z : Msg L × Msg L => theta M φ z.1 z.2 a e :=
  ((φ a e).continuous.comp (attach_cont M)).div M.link_cont fun z => (M.link_pos z.1 z.2).ne'

theorem theta_abs (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x v : Msg L) (a e : L) :
    |theta M φ x v a e| ≤ K/d := by
  unfold theta
  rw [abs_div,abs_of_pos (M.link_pos x v)]
  exact div_le_div₀ hK ((h a e).1 _) hd (link_box M hw x v).1

theorem theta_near (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hK : 0 ≤ K)
    {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x y v w : Msg L) (a e : L) :
    |theta M φ x v a e-theta M φ y w a e| ≤ 3*b*K/d^2*(distance₁ x y+distance₁ v w) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw a a)
  have hl := M.link_pos x v
  have hl' := M.link_pos y w
  have hD : 0 ≤ distance₁ x y+distance₁ v w := add_nonneg (dist_nonneg' _ _) (dist_nonneg' _ _)
  have hs : theta M φ x v a e-theta M φ y w a e =
      (φ a e (attach M x v)-φ a e (attach M y w))/M.link x v+
        φ a e (attach M y w)*(M.link y w-M.link x v)/(M.link x v*M.link y w) := by
    unfold theta
    field_simp
    ring
  have h₁ : |(φ a e (attach M x v)-φ a e (attach M y w))/M.link x v| ≤
      K*(2*b/d*(distance₁ x y+distance₁ v w))/d := by
    rw [abs_div,abs_of_pos hl]
    exact div_le_div₀ (by positivity) (((h a e).2 _ _).trans
      (mul_le_mul_of_nonneg_left (attach_near M hd hw x y v w) hK)) hd (link_box M hw x v).1
  have h₂ : |φ a e (attach M y w)*(M.link y w-M.link x v)/(M.link x v*M.link y w)| ≤
      K*(b*(distance₁ x y+distance₁ v w))/(d*d) := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hl hl'),abs_sub_comm]
    exact div_le_div₀ (by positivity) (mul_le_mul ((h a e).1 _)
      (link_near M hw x y v w) (abs_nonneg _) hK) (by positivity)
      (mul_le_mul (link_box M hw x v).1 (link_box M hw y w).1 hd.le hl.le)
  rw [hs]
  apply (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq _)
  field_simp
  ring

/-- A quadratic function of the hidden part. -/
def quad (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  ⟨fun u => ∑ a, ∑ e, hide M π u.val a*hide M π u.val e*φ a e u,
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun e _ =>
      ((hide_cont a).mul (hide_cont e)).mul (φ a e).continuous⟩

theorem quad_apply (φ : L → L → C(Msg L,ℝ)) (u : Msg L) :
    quad M π φ u = form (hide M π u.val) (hide M π u.val) (fun a e => φ a e u) := rfl

theorem quad_class (φ : L → L → C(Msg L,ℝ)) {u : Msg L} (h : blur M π u = u) :
    quad M π φ u = 0 := by
  rw [quad_apply]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => by
    rw [hide_msg,h,sub_self,zero_mul,zero_mul]

theorem quad_abs {φ : L → L → C(Msg L,ℝ)} (hK : 0 ≤ K) (h : ∀ a e, Soft K (φ a e)) (u : Msg L) :
    |quad M π φ u| ≤ K*rough M π u^2 := by
  have hh := two_sum (hide_rough (M := M) (π := π) u).le (hide_rough (M := M) (π := π) u).le
    (fun a e => (h a e).1 u) hK
  rw [quad_apply]
  exact hh.trans_eq (by ring)

/-- The difference of two values, in terms of the hidden part of one of them. -/
theorem quad_lip {φ : L → L → C(Msg L,ℝ)} (hK : 0 ≤ K) (h : ∀ a e, Soft K (φ a e))
    (u v : Msg L) :
    |quad M π φ u-quad M π φ v| ≤ 8*K*(rough M π v+distance₁ u v)*distance₁ u v := by
  have hD := dist_nonneg' u v
  have hv := rough_nonneg M π v
  have hu := rough_shift M π u v
  have hv₂ := rough_le M π v
  rw [quad_apply,quad_apply]
  have h₁ := form_near (β := rough M π v+2*distance₁ u v) (α := rough M π v)
    ((hide_rough (M := M) (π := π) u).le.trans hu) (hide_rough (M := M) (π := π) v).le
    ((hide_rough (M := M) (π := π) v).le.trans (by linarith)) (hide_lip (M := M) (π := π) u v)
    (hide_lip (M := M) (π := π) u v) (fun a e => (h a e).1 u) (fun a e => (h a e).2 u v) hK
    (by positivity)
  apply h₁.trans
  have h₂ : rough M π v*(rough M π v+2*distance₁ u v)*(K*distance₁ u v) ≤
      2*(rough M π v+2*distance₁ u v)*(K*distance₁ u v) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv₂ (by positivity)) (by positivity)
  have h₃ : 0 ≤ K*distance₁ u v*distance₁ u v := by positivity
  have h₄ : 0 ≤ K*rough M π v*distance₁ u v := by positivity
  linarith

theorem quad_insert (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) :
    M.link x v*quad M π φ (attach M x v) =
      form (mix M π x.val v.val) (mix M π x.val v.val) (theta M φ x v) := by
  rw [quad_apply]
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mix_link,mix_link,theta]
  have := (M.link_pos x v).ne'
  field_simp

/-- The term with a hidden vertex and a hidden child. -/
def cross (M : SBM L) (π : Grouping L C) (φ : L → L → C(Msg L,ℝ)) (x v : Msg L) : ℝ :=
  form (mix M π x.val (blur M π v).val) (mix M π (blur M π x).val v.val)
    (theta M φ (blur M π x) (blur M π v))+
  form (mix M π (blur M π x).val v.val) (mix M π x.val (blur M π v).val)
    (theta M φ (blur M π x) (blur M π v))

theorem quad_mixed (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e)) (x v : Msg L) :
    |M.link x v*quad M π φ (attach M x v)-
        M.link x (blur M π v)*quad M π φ (attach M x (blur M π v))-
        M.link (blur M π x) v*quad M π φ (attach M (blur M π x) v)-cross M π φ x v| ≤
      12*b^2*(3*b*K/d^2+K/d)*(rough M π x*rough M π v*(rough M π x+rough M π v)) := by
  obtain ⟨c,-⟩ := SBM.some_pos x
  have hb : 0 ≤ b := (abs_nonneg _).trans (kernel_abs M hw c c)
  have hr := rough_nonneg M π x
  have hq := rough_nonneg M π v
  have hr₂ := rough_le M π x
  have hq₂ := rough_le M π v
  let r := rough M π x
  let q := rough M π v
  have hrq : r*q ≤ r+q := by
    have h₁ : r*q ≤ 2*q := mul_le_mul_of_nonneg_right hr₂ hq
    have h₂ : r*q ≤ r*2 := mul_le_mul_of_nonneg_left hq₂ hr
    linarith
  have n₁ (a e : L) : |theta M φ x v a e-theta M φ x (blur M π v) a e| ≤ 3*b*K/d^2*q := by
    have h₁ := theta_near hd hw hK h x x v (blur M π v) a e
    rwa [dist_self',zero_add] at h₁
  have n₂ (a e : L) : |theta M φ x v a e-theta M φ (blur M π x) v a e| ≤ 3*b*K/d^2*r := by
    have h₁ := theta_near hd hw hK h x (blur M π x) v v a e
    rwa [dist_self',add_zero] at h₁
  have n₃ (a e : L) : |theta M φ x v a e-theta M φ (blur M π x) (blur M π v) a e| ≤
      3*b*K/d^2*(r+q) := theta_near hd hw hK h x (blur M π x) v (blur M π v) a e
  have hα : ∑ a, |mix M π x.val (blur M π v).val a| ≤ 2*b*r := vertex_abs he hw x v
  have hβ : ∑ a, |mix M π (blur M π x).val v.val a| ≤ 2*b*q := child_abs he hw x v
  have hγ : ∑ a, |mix M π (hide M π x.val) (hide M π v.val) a| ≤ 2*b*(r*q) :=
    both_abs (π := π) hw x v
  have hs : ∑ a, |mix M π x.val v.val a| ≤ 2*b*(2*(r+q)) := by
    have h₁ (a : L) : |mix M π x.val v.val a| ≤ |mix M π x.val (blur M π v).val a|+
        |mix M π (blur M π x).val v.val a|+|mix M π (hide M π x.val) (hide M π v.val) a| := by
      rw [mix_split he]
      exact abs_add_three _ _ _
    apply (Finset.sum_le_sum fun a _ => h₁ a).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    have h₂ := mul_le_mul_of_nonneg_left hrq (by positivity : 0 ≤ 2*b)
    linarith
  have ht := theta_abs hd hw hK h x v
  have hKd : 0 ≤ K/d := by positivity
  rw [quad_insert,quad_insert,quad_insert,cross,form_split _ _ _ _ (mix_split he x v)]
  have t₁ := two_sum hα hα n₁ (by positivity)
  have t₂ := two_sum hβ hβ n₂ (by positivity)
  have t₃ := two_sum hα hβ n₃ (by positivity)
  have t₄ := two_sum hβ hα n₃ (by positivity)
  have t₅ := two_sum hγ hs ht hKd
  have t₆ := two_sum hα hγ ht hKd
  have t₇ := two_sum hβ hγ ht hKd
  refine (abs_add_three _ _ _).trans ?_
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add t₁ t₂))
    ((abs_add_le _ _).trans (add_le_add t₃ t₄))) ((abs_add_le _ _).trans
      (add_le_add t₅ ((abs_add_le _ _).trans (add_le_add t₆ t₇))))).trans ?_
  apply le_of_eq
  change _ = 12*b^2*(3*b*K/d^2+K/d)*(r*q*(r+q))
  ring

end Inside
end Visibility

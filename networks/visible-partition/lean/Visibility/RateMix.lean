module
public import Visibility.RateReplace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The hidden part of a message after one insertion is bilinear in the two messages.
So a linear or quadratic function of the hidden part splits into the part coming
from the vertex, the part coming from the child, and mixed terms.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L) (π : Grouping L C)

/-- The part of a vector inside the classes. -/
def hide (y : L → ℝ) (a : L) : ℝ :=
  y a-M.prior.weight a*((∑ i, if π.val i = π.val a then y i else 0)/
    (M.coarsePrior π).weight (π.val a))

theorem hide_msg (u : Msg L) (a : L) : hide M π u.val a = u.val a-(blur M π u).val a := rfl

theorem hide_smul (r : ℝ) (y : L → ℝ) (a : L) :
    hide M π (fun i => r*y i) a = r*hide M π y a := by
  have h : (∑ i, if π.val i = π.val a then r*y i else 0) =
      r*∑ i, if π.val i = π.val a then y i else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  unfold hide
  rw [h]
  ring

theorem hide_sub (y z : L → ℝ) (a : L) :
    hide M π (fun i => y i-z i) a = hide M π y a-hide M π z a := by
  have h : (∑ i, if π.val i = π.val a then y i-z i else 0) =
      (∑ i, if π.val i = π.val a then y i else 0)-
        ∑ i, if π.val i = π.val a then z i else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  unfold hide
  rw [h]
  ring

theorem hide_sum (y : L → L → ℝ) (a : L) :
    hide M π (fun i => ∑ c, y c i) a = ∑ c, hide M π (y c) a := by
  have h : (∑ i, if π.val i = π.val a then ∑ c, y c i else 0) =
      ∑ c, ∑ i, if π.val i = π.val a then y c i else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  unfold hide
  rw [h,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div]

theorem hide_abs (y : L → ℝ) : ∑ a, |hide M π y a| ≤ 2*∑ a, |y a| := by
  let g := fun e : C => ∑ i, if π.val i = e then |y i| else 0
  have h (a : L) : |hide M π y a| ≤ |y a|+M.splitWeight π g a := by
    unfold hide
    apply (abs_sub _ _).trans
    apply add_le_add le_rfl
    rw [abs_mul,abs_div,abs_of_pos (M.full a),abs_of_pos (M.coarse_pos π _)]
    apply mul_le_mul_of_nonneg_left _ (M.full a).le
    apply div_le_div_of_nonneg_right _ (M.coarse_pos π _).le
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by split <;> simp
  apply (Finset.sum_le_sum fun a _ => h a).trans
  rw [Finset.sum_add_distrib,M.split_total π]
  have hg : ∑ e, g e = ∑ a, |y a| := by
    unfold g
    rw [Finset.sum_comm]
    simp
  rw [hg]
  linarith

/-- The hidden part of the product of a vector with the field of another. -/
def mix (x v : L → ℝ) (a : L) : ℝ := hide M π (fun i => x i*∑ j, M.kernel i j*v j) a

theorem mix_link (x v : Msg L) (a : L) :
    mix M π x.val v.val a = M.link x v*hide M π (attach M x v).val a := by
  rw [← hide_smul]
  unfold mix
  congr 1
  funext i
  exact (link_val M x v i).symm

theorem mix_left (x y v : L → ℝ) (a : L) :
    mix M π (fun i => x i-y i) v a = mix M π x v a-mix M π y v a := by
  unfold mix
  rw [← hide_sub]
  congr 1
  funext i
  ring

theorem mix_right (x v w : L → ℝ) (a : L) :
    mix M π x (fun i => v i-w i) a = mix M π x v a-mix M π x w a := by
  unfold mix
  rw [← hide_sub]
  congr 1
  funext i
  simp only [mul_sub,Finset.sum_sub_distrib]

/-- The effect of one coordinate of the child. -/
def pull (x : L → ℝ) (c a : L) : ℝ := hide M π (fun i => x i*M.kernel i c) a

theorem mix_pull (x v : L → ℝ) (a : L) : mix M π x v a = ∑ c, v c*pull M π x c a := by
  unfold mix pull
  simp only [← hide_smul]
  rw [← hide_sum]
  congr 1
  funext i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem pull_sub (x y : L → ℝ) (c a : L) :
    pull M π (fun i => x i-y i) c a = pull M π x c a-pull M π y c a := by
  unfold pull
  rw [← hide_sub]
  congr 1
  funext i
  ring

variable {M π} {d b : ℝ}

theorem pull_abs (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x : L → ℝ) (c : L) :
    ∑ a, |pull M π x c a| ≤ 2*b*∑ a, |x a| := by
  apply (hide_abs M π _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (kernel_abs M hw i c) (abs_nonneg _)

theorem mix_abs (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x v : L → ℝ) :
    ∑ a, |mix M π x v a| ≤ 2*b*((∑ a, |x a|)*∑ a, |v a|) := by
  have h (a : L) : |mix M π x v a| ≤ ∑ c, |v c| * |pull M π x c a| := by
    rw [mix_pull]
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    exact Finset.sum_congr rfl fun c _ => abs_mul _ _
  apply (Finset.sum_le_sum fun a _ => h a).trans
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (pull_abs hw x c) (abs_nonneg _)).trans_eq
  rw [← Finset.sum_mul]
  ring

theorem msg_abs (u : Msg L) : ∑ a, |u.val a| = 1 := by
  simp only [fun a => abs_of_nonneg (u.property.1 a),u.property.2]

theorem hide_rough (u : Msg L) : ∑ a, |hide M π u.val a| = rough M π u := rfl

/-- The vector form of the hidden part. -/
theorem hide_fun (u : Msg L) : hide M π u.val = fun i => u.val i-(blur M π u).val i := rfl

theorem mix_class (he : M.Equitable π) (x v : Msg L) (a : L) :
    mix M π (blur M π x).val (blur M π v).val a = 0 := by
  rw [mix_link,hide_msg,attach_class he (blur_blur M π x) (blur_blur M π v),sub_self,mul_zero]

theorem mix_vertex (he : M.Equitable π) (x v : Msg L) (a : L) :
    mix M π x.val (blur M π v).val a = mix M π (hide M π x.val) (blur M π v).val a := by
  rw [hide_fun,mix_left,mix_class he,sub_zero]

theorem mix_child (he : M.Equitable π) (x v : Msg L) (a : L) :
    mix M π (blur M π x).val v.val a = mix M π (blur M π x).val (hide M π v.val) a := by
  rw [hide_fun,mix_right,mix_class he,sub_zero]

theorem mix_split (he : M.Equitable π) (x v : Msg L) (a : L) :
    mix M π x.val v.val a = mix M π x.val (blur M π v).val a+mix M π (blur M π x).val v.val a+
      mix M π (hide M π x.val) (hide M π v.val) a := by
  rw [hide_fun v,mix_right,hide_fun x,mix_left,mix_left,mix_class he]
  ring

theorem vertex_abs (he : M.Equitable π) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (x v : Msg L) :
    ∑ a, |mix M π x.val (blur M π v).val a| ≤ 2*b*rough M π x := by
  simp only [mix_vertex he]
  apply (mix_abs hw _ _).trans_eq
  rw [msg_abs,hide_rough,mul_one]

theorem child_abs (he : M.Equitable π) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (x v : Msg L) :
    ∑ a, |mix M π (blur M π x).val v.val a| ≤ 2*b*rough M π v := by
  simp only [mix_child he]
  apply (mix_abs hw _ _).trans_eq
  rw [msg_abs,hide_rough,one_mul]

theorem both_abs (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x v : Msg L) :
    ∑ a, |mix M π (hide M π x.val) (hide M π v.val) a| ≤ 2*b*(rough M π x*rough M π v) := by
  apply (mix_abs hw _ _).trans_eq
  rw [hide_rough,hide_rough]

/-! ### Finite sums -/

theorem one_sum {A T : L → ℝ} {α τ : ℝ} (hA : ∑ a, |A a| ≤ α) (hT : ∀ a, |T a| ≤ τ)
    (hτ : 0 ≤ τ) : |∑ a, A a*T a| ≤ α*τ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, |A a| * τ := Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hT a) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hA hτ

theorem two_sum {A B : L → ℝ} {T : L → L → ℝ} {α β τ : ℝ} (hA : ∑ a, |A a| ≤ α)
    (hB : ∑ a, |B a| ≤ β) (hT : ∀ a c, |T a c| ≤ τ) (hτ : 0 ≤ τ) :
    |∑ a, ∑ c, A a*B c*T a c| ≤ α*β*τ := by
  have hβ : 0 ≤ β := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hB
  have h (a : L) : |∑ c, B c*T a c| ≤ β*τ := one_sum hB (hT a) hτ
  have hh := one_sum (T := fun a => ∑ c, B c*T a c) hA h (mul_nonneg hβ hτ)
  simpa only [Finset.mul_sum,mul_assoc] using hh

end Inside
end Visibility

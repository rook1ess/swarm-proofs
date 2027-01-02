module
public import Visibility.GroupsGoals
public import Visibility.InsertedAverage
public import Visibility.QuotientBP
public import Visibility.Projection
public import Visibility.ShiftCoupling

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The part of a message that the classes do not show, and its passage through one
step of the recursion. The grouping is equitable, so a message that only depends
on the class stays so.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L) (π : Grouping L C)

theorem aggregate_lift (v : Msg C) : aggregate π (M.liftMsg π v) = v := by
  apply Subtype.ext
  funext c
  have h := M.split_sum π v.val (fun a => if π.val a = c then (1:ℝ) else 0)
  have h₁ (e : C) : (M.within π e).expect (fun a => if π.val a = c then (1:ℝ) else 0) =
      if e = c then 1 else 0 := M.within_const π e _ _ fun a ha => by rw [ha]
  simp only [h₁,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

/-- The message that remembers only the class. -/
def blur (u : Msg L) : Msg L := M.liftMsg π (aggregate π u)

theorem blur_val (u : Msg L) (a : L) : (blur M π u).val a =
    M.prior.weight a*((aggregate π u).val (π.val a)/(M.coarsePrior π).weight (π.val a)) := rfl

theorem blur_blur (u : Msg L) : blur M π (blur M π u) = blur M π u := by
  unfold blur
  rw [aggregate_lift]

theorem blur_cont : Continuous (blur M π) := (M.lift_cont π).comp (aggregate_cont π)

/-! ### Distances -/

omit [Fintype C] [DecidableEq C] in
theorem dist_cont : Continuous (fun z : Msg L × Msg L => distance₁ z.1 z.2) :=
  continuous_finsetSum _ fun a _ =>
    (((coord_cont a).comp continuous_fst).sub ((coord_cont a).comp continuous_snd)).abs

theorem dist_nonneg' (u v : Msg L) : 0 ≤ distance₁ u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dist_self' (u : Msg L) : distance₁ u u = 0 := by simp [distance₁]

theorem dist_comm' (u v : Msg L) : distance₁ u v = distance₁ v u :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem dist_tri (u v w : Msg L) : distance₁ u w ≤ distance₁ u v+distance₁ v w := by
  unfold distance₁
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _

theorem dist_coord (u v : Msg L) (a : L) : |u.val a-v.val a| ≤ distance₁ u v :=
  Finset.single_le_sum (f := fun a => |u.val a-v.val a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)

theorem blur_dist (u v : Msg L) :
    distance₁ (blur M π u) (blur M π v) ≤ distance₁ u v := by
  have h₁ (a : L) : |(blur M π u).val a-(blur M π v).val a| =
      M.splitWeight π (fun c => |(aggregate π u).val c-(aggregate π v).val c|) a := by
    rw [blur_val,blur_val,← mul_sub,← sub_div,abs_mul,abs_div,abs_of_pos (M.full a),
      abs_of_pos (M.coarse_pos π _)]
    rfl
  unfold distance₁
  rw [Finset.sum_congr rfl fun a _ => h₁ a,M.split_total π]
  have h₂ (c : C) : |(aggregate π u).val c-(aggregate π v).val c| ≤
      ∑ a, if π.val a = c then |u.val a-v.val a| else 0 := by
    change |(∑ a, if π.val a = c then u.val a else 0)-
      ∑ a, if π.val a = c then v.val a else 0| ≤ _
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro a _
    split <;> simp
  apply (Finset.sum_le_sum fun c _ => h₂ c).trans_eq
  rw [Finset.sum_comm]
  simp

/-- The size of the part of a message inside the classes. -/
def rough (u : Msg L) : ℝ := distance₁ u (blur M π u)

theorem rough_nonneg (u : Msg L) : 0 ≤ rough M π u := dist_nonneg' _ _

theorem rough_le (u : Msg L) : rough M π u ≤ 2 := distance_le_two _ _

theorem rough_cont : Continuous (rough M π) :=
  dist_cont.comp (continuous_id.prodMk (blur_cont M π))

theorem rough_class {w : Msg L} (h : blur M π w = w) : rough M π w = 0 := by
  rw [rough,h,dist_self']

theorem rough_blur (u : Msg L) : rough M π (blur M π u) = 0 :=
  rough_class M π (blur_blur M π u)

theorem rough_shift (u v : Msg L) : rough M π u ≤ rough M π v+2*distance₁ u v := by
  have h₁ := dist_tri u v (blur M π u)
  have h₂ := dist_tri v (blur M π v) (blur M π u)
  have h₃ := blur_dist M π v u
  rw [dist_comm' v u] at h₃
  unfold rough
  linarith

theorem rough_near {w : Msg L} (h : blur M π w = w) (u : Msg L) :
    rough M π u ≤ 2*distance₁ u w := by
  simpa only [rough_class M π h,zero_add] using rough_shift M π u w

/-! ### One step of the recursion -/

variable {d b : ℝ}

omit [Fintype C] [DecidableEq C] in
theorem field_box (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (a : L) (v : Msg L) :
    M.field a v ∈ Set.Icc d b := by
  unfold SBM.field linearTest
  constructor
  · calc
      d = ∑ i, d*v.val i := by rw [← Finset.mul_sum,v.property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw a i).1 (v.property.1 i)
  · calc
      _ ≤ ∑ i, b*v.val i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw a i).2 (v.property.1 i)
      _ = b := by rw [← Finset.mul_sum,v.property.2,mul_one]

theorem link_box (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x v : Msg L) :
    M.link x v ∈ Set.Icc d b := by
  unfold SBM.link
  constructor
  · calc
      d = ∑ i, x.val i*d := by rw [← Finset.sum_mul,x.property.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (field_box M hw i v).1 (x.property.1 i)
  · calc
      _ ≤ ∑ i, x.val i*b := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (field_box M hw i v).2 (x.property.1 i)
      _ = b := by rw [← Finset.sum_mul,x.property.2,one_mul]

theorem kernel_abs (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (a i : L) :
    |M.kernel a i| ≤ b := by
  rw [abs_of_pos (M.positive a i)]
  exact (hw a i).2

theorem field_near (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (a : L) (u v : Msg L) :
    |M.field a u-M.field a v| ≤ b*distance₁ u v := by
  unfold SBM.field linearTest distance₁
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_pos (M.positive a i)]
  exact mul_le_mul_of_nonneg_right (hw a i).2 (abs_nonneg _)

theorem link_val (x v : Msg L) (a : L) :
    M.link x v*(attach M x v).val a = x.val a*M.field a v :=
  mul_div_cancel₀ _ (M.link_pos x v).ne'

theorem joint_near (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x y u v : Msg L) :
    jointGap (M.link x u) (M.link y v) (attach M x u) (attach M y v) ≤
      b*(distance₁ x y+distance₁ u v) := by
  have h (a : L) : |M.link x u*(attach M x u).val a-M.link y v*(attach M y v).val a| ≤
      b*|x.val a-y.val a|+y.val a*(b*distance₁ u v) := by
    rw [link_val,link_val,show x.val a*M.field a u-y.val a*M.field a v =
      M.field a u*(x.val a-y.val a)+y.val a*(M.field a u-M.field a v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (y.property.1 a),
      abs_of_pos (M.field_pos a u)]
    exact add_le_add (mul_le_mul_of_nonneg_right (field_box M hw a u).2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (field_near M hw a u v) (y.property.1 a))
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,y.property.2,one_mul,mul_add]
  rfl

theorem link_near (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x y u v : Msg L) :
    |M.link x u-M.link y v| ≤ b*(distance₁ x y+distance₁ u v) :=
  (mass_gap _ _ _ _).trans (joint_near M hw x y u v)

theorem attach_near (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x y u v : Msg L) :
    distance₁ (attach M x u) (attach M y v) ≤ 2*b/d*(distance₁ x y+distance₁ u v) := by
  have h₁ := (root_gap (M.link x u) (M.link y v) (attach M x u) (attach M y v)).trans
    (mul_le_mul_of_nonneg_left (joint_near M hw x y u v) two_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right (link_box M hw y v).1
    (dist_nonneg' (attach M x u) (attach M y v))
  rw [show 2*b/d*(distance₁ x y+distance₁ u v) =
    (2*(b*(distance₁ x y+distance₁ u v)))/d by ring,le_div_iff₀ hd,mul_comm]
  exact h₂.trans h₁

/-! ### Equitable groupings -/

theorem class_sum (g : C → ℝ) (u : Msg L) :
    ∑ a, u.val a*g (π.val a) = ∑ c, (aggregate π u).val c*g c := by
  change _ = ∑ c, (∑ a, if π.val a = c then u.val a else 0)*g c
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem aggregate_blur (u : Msg L) : aggregate π (blur M π u) = aggregate π u :=
  aggregate_lift M π _

variable {M π}

/-- The link to a message that only depends on the class only sees the class. -/
theorem link_blur (he : M.Equitable π) (x v : Msg L) :
    M.link (blur M π x) (blur M π v) = M.link (blur M π x) v := by
  have h (v : Msg L) : M.link (blur M π x) v =
      ∑ c, (aggregate π v).val c*(M.quotient π).field c (aggregate π x) := by
    rw [M.link_comm]
    unfold SBM.link blur
    simp only [M.field_lift π he]
    exact class_sum π (fun c => (M.quotient π).field c (aggregate π x)) v
  rw [h,h,aggregate_blur]

theorem attach_lift (he : M.Equitable π) (x v : Msg C) :
    attach M (M.liftMsg π x) (M.liftMsg π v) =
      M.liftMsg π (attach (M.quotient π) x v) := by
  apply Subtype.ext
  funext a
  change M.prior.weight a*(x.val (π.val a)/(M.coarsePrior π).weight (π.val a))*
      M.field a (M.liftMsg π v)/M.link (M.liftMsg π x) (M.liftMsg π v) =
    M.prior.weight a*((x.val (π.val a)*(M.quotient π).field (π.val a) v/
      (M.quotient π).link x v)/(M.coarsePrior π).weight (π.val a))
  rw [M.field_lift π he,M.link_lift π he]
  ring

theorem attach_class (he : M.Equitable π) {x v : Msg L} (hx : blur M π x = x)
    (hv : blur M π v = v) : blur M π (attach M x v) = attach M x v := by
  rw [← hx,← hv]
  unfold blur
  rw [attach_lift he,aggregate_lift]

/-- One insertion spreads the part inside the classes by at most a constant. -/
theorem rough_attach (he : M.Equitable π) (hd : 0 < d)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x v : Msg L) :
    rough M π (attach M x v) ≤ 4*b/d*(rough M π x+rough M π v) := by
  have h := rough_near M π (attach_class he (blur_blur M π x) (blur_blur M π v)) (attach M x v)
  apply h.trans
  have h₁ := attach_near M hd hw x (blur M π x) v (blur M π v)
  apply (mul_le_mul_of_nonneg_left h₁ two_pos.le).trans_eq
  unfold rough
  ring

end Inside
end Visibility

module
public import Visibility.GroupsEdges
public import Visibility.SegmentPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Predicted edge intensities in terms of the posterior of the classes of the
two ends. The corrections are the hidden part and the covariances. -/

set_option linter.unusedSectionVars false

namespace Split
open Leaf Walk SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L) (π : Grouping L C)
  {n : ℕ} {d b θ : ℝ}

/-- The label of vertex `i` lies in class `c`. -/
def inClass (i : Fin n) (c : C) (x : Labels n L) : ℝ := if π.val (x i) = c then 1 else 0

theorem inClass_mem (i : Fin n) (c : C) (x : Labels n L) : inClass π i c x ∈ Set.Icc (0:ℝ) 1 := by
  unfold inClass
  split <;> simp

theorem inClass_sum (i : Fin n) (x : Labels n L) : ∑ c, inClass π i c x = 1 := by
  simp [inClass]

/-- The posterior of the class of one vertex. -/
def coarse (P : FiniteLaw (Labels n L)) (i : Fin n) : Msg C :=
  ⟨fun c => P.expect (inClass π i c),fun c => P.expect_nonneg fun x => (inClass_mem π i c x).1,by
    rw [← expect_fintype_sum]
    simp only [inClass_sum,expect_const]⟩

def classCov (P : FiniteLaw (Labels n L)) (i j : Fin n) (c e : C) : ℝ :=
  P.covariance (inClass π i c) (inClass π j e)

/-- The square of the covariance matrix of the classes, per vertex. -/
def classDep (P : FiniteLaw (Labels n L)) : ℝ :=
  1/(n:ℝ)*∑ i, ∑ j, ∑ c, ∑ e, classCov π P i j c e^2

/-- The hidden part of the predicted intensities, per vertex. -/
def hiddenPart (P : FiniteLaw (Labels n L)) : ℝ :=
  1/(n:ℝ)*∑ e : Edge n, (P.expect fun l => M.difference (M.flatten π) (l e.val.1) (l e.val.2))^2

theorem classDep_nonneg (P : FiniteLaw (Labels n L)) : 0 ≤ classDep π P :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem hiddenPart_nonneg (P : FiniteLaw (Labels n L)) : 0 ≤ hiddenPart M π P :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem flat_expand (P : FiniteLaw (Labels n L)) (i j : Fin n) :
    P.expect (fun x => (M.flatten π).kernel (x i) (x j))-
      (M.quotient π).link (coarse π P i) (coarse π P j) =
      ∑ c, ∑ e, (M.quotient π).kernel c e*classCov π P i j c e := by
  have h (x : Labels n L) : (M.flatten π).kernel (x i) (x j) =
      ∑ c, ∑ e, (M.quotient π).kernel c e*(inClass π i c x*inClass π j e x) := by
    change (M.quotient π).kernel (π.val (x i)) (π.val (x j)) = _
    simp [inClass]
  simp only [h,expect_fintype_sum,expect_mul_left,link,field,linearTest,coarse,classCov,
    covariance,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring

theorem flat_sq (hd : 0 < d) (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b)
    (P : FiniteLaw (Labels n L)) (i j : Fin n) :
    (P.expect (fun x => (M.flatten π).kernel (x i) (x j))-
      (M.quotient π).link (coarse π P i) (coarse π P j))^2 ≤
      Fintype.card C^2*b^2*∑ c, ∑ e, classCov π P i j c e^2 := by
  rw [flat_expand]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (C × C))
    (fun z => (M.quotient π).kernel z.1 z.2) (fun z => classCov π P i j z.1 z.2)
  simp only [Fintype.sum_prod_type] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ =>
    pow_le_pow_left₀ (hd.le.trans (hw c e).1) (hw c e).2 2).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem flat_total [NeZero n] (hd : 0 < d) (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b)
    (P : FiniteLaw (Labels n L)) :
    1/(n:ℝ)*∑ e : Edge n, (P.expect (fun x => (M.flatten π).kernel (x e.val.1) (x e.val.2))-
      (M.quotient π).link (coarse π P e.val.1) (coarse π P e.val.2))^2 ≤
      Fintype.card C^2*b^2*classDep π P := by
  let φ := fun i j => ∑ c, ∑ e, classCov π P i j c e^2
  have hφ (i j) : 0 ≤ φ i j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := edge_sum φ fun i j => by
    change ∑ c, ∑ e, _ = ∑ c, ∑ e, _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    unfold classCov covariance
    simp only [mul_comm]
  have h₀ : 0 ≤ ∑ i, φ i i := Finset.sum_nonneg fun i _ => hφ i i
  have h₁ : 0 ≤ ∑ e : Edge n, φ e.val.1 e.val.2 := Finset.sum_nonneg fun _ _ => hφ _ _
  have h₂ := Finset.sum_le_sum fun (e : Edge n) (_ : e ∈ Finset.univ) =>
    flat_sq M π hd hw P e.val.1 e.val.2
  rw [← Finset.mul_sum] at h₂
  have h₃ : ∑ e : Edge n, φ e.val.1 e.val.2 ≤ ∑ i, ∑ j, φ i j := by linarith
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (Fintype.card C:ℝ)^2*b^2 by positivity))) (show 0 ≤ 1/(n:ℝ) by positivity)
  exact h₄.trans_eq (by rw [classDep]; ring)

/-- The predicted edges against the product of the class posteriors. -/
theorem pair_reduce [NeZero n] (hd : 0 < d) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) (hθ : 0 < θ)
    (P Q : FiniteLaw (Labels n L)) :
    pairKL M (M.flatten π) P Q ≤
      (1+6*b*θ/d)*(1/(n:ℝ)*∑ e : Edge n, intensityKL
        ((M.quotient π).link (coarse π P e.val.1) (coarse π P e.val.2))
        ((M.quotient π).link (coarse π Q e.val.1) (coarse π Q e.val.2)))+
      (2+1/θ)/d*(2*hiddenPart M π P+Fintype.card C^2*b^2*(2*classDep π P+classDep π Q)) := by
  have mean (r : FiniteLaw (Labels n L)) {f : Labels n L → ℝ} (hf : ∀ x, f x ∈ Set.Icc d b) :
      r.expect f ∈ Set.Icc d b :=
    ⟨(r.expect_const d).symm.le.trans (r.expect_mono fun x => (hf x).1),
      (r.expect_mono fun x => (hf x).2).trans_eq (r.expect_const b)⟩
  let u := fun e : Edge n => P.expect fun x => M.weights n x e
  let r := fun e : Edge n => Q.expect fun x => (M.flatten π).weights n x e
  let u' := fun e : Edge n => (M.quotient π).link (coarse π P e.val.1) (coarse π P e.val.2)
  let r' := fun e : Edge n => (M.quotient π).link (coarse π Q e.val.1) (coarse π Q e.val.2)
  let β := fun e : Edge n =>
    P.expect fun l => M.difference (M.flatten π) (l e.val.1) (l e.val.2)
  let κ := fun e : Edge n => P.expect (fun x => (M.flatten π).kernel (x e.val.1) (x e.val.2))-u' e
  have he (e : Edge n) : u e-u' e = β e+κ e := by
    simp only [u,κ,β,difference,expect_sub]
    change P.expect (fun x => M.kernel _ _)-_ = _
    ring
  have h (e : Edge n) : intensityKL (u e) (r e) ≤ (1+6*b*θ/d)*intensityKL (u' e) (r' e)+
      (2+1/θ)/d*(2*β e^2+2*κ e^2+(r e-r' e)^2) := by
    have h := kl_absorb (u := u e) (r := r e) hd hθ
      (mean P fun x => hm (x e.val.1) (x e.val.2))
      (mean Q fun x => hw (π.val (x e.val.1)) (π.val (x e.val.2)))
      (link_mem hw (coarse π P e.val.1) (coarse π P e.val.2))
      (link_mem hw (coarse π Q e.val.1) (coarse π Q e.val.2))
    apply h.trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    change (u e-u' e)^2+(r e-r' e)^2 ≤ _
    rw [he]
    linarith [sq_nonneg (β e-κ e),sq (β e+κ e),sq (β e-κ e)]
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h e)
    (show 0 ≤ 1/(n:ℝ) by positivity)
  change pairKL M (M.flatten π) P Q ≤ _ at hs
  apply hs.trans
  have hP := flat_total M π hd hw P
  have hQ := flat_total M π hd hw Q
  change 1/(n:ℝ)*∑ e, κ e^2 ≤ _ at hP
  change 1/(n:ℝ)*∑ e, (r e-r' e)^2 ≤ _ at hQ
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  have hc : 0 ≤ (2+1/θ)/d := by positivity
  have hf := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP
    (show (0:ℝ) ≤ 2 by norm_num)) hQ) hc
  unfold hiddenPart
  change _ ≤ _+(2+1/θ)/d*(2*(1/(n:ℝ)*∑ e, β e^2)+_)
  nlinarith [hf]

end Split
end Visibility

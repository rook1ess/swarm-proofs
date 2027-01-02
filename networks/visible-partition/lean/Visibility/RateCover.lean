module
public import Visibility.RateGain
public import Visibility.RateNoChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The dependence of the vertices and the hidden part of the predicted edges are
bounded by the covariances that the two kinds of marks control.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {d b ρ : ℝ} {n : ℕ}

/-- The label of a vertex. -/
def labelFn (z : Fin n × L) : Labels n L → ℝ := indic (labelsAt n z.1) z.2

/-- The hidden part of the label of a vertex. -/
def hiddenFn (M : SBM L) (π : Grouping L C) (z : Fin n × L) (x : Labels n L) : ℝ :=
  hideTest M π z.2 (x z.1)

def classOf (π : Grouping L C) (j : Fin n) (x : Labels n L) : C := π.val (x j)

/-- All squared covariances between labels and classes. -/
def classCovs (π : Grouping L C) (P : FiniteLaw (Labels n L)) : ℝ :=
  ∑ j : Fin n, spreadsOf (classOf π j) labelFn P

/-- All squared covariances between hidden parts and labels. -/
def labelCovs (M : SBM L) (π : Grouping L C) (P : FiniteLaw (Labels n L)) : ℝ :=
  ∑ j : Fin n, spreadsOf (labelsAt n j) (hiddenFn M π) P

omit [Nonempty L] in
theorem classCovs_nonneg (P : FiniteLaw (Labels n L)) : 0 ≤ classCovs π P :=
  Finset.sum_nonneg fun _ _ => spreadsOf_nonneg _ _ _

omit [Nonempty L] in
theorem labelCovs_nonneg (P : FiniteLaw (Labels n L)) : 0 ≤ labelCovs M π P :=
  Finset.sum_nonneg fun _ _ => spreadsOf_nonneg _ _ _

theorem cov_swap {X : Type*} [Fintype X] (P : FiniteLaw X) (f g : X → ℝ) :
    P.covariance f g = P.covariance g f := by
  unfold covariance
  rw [mul_comm (P.expect f)]
  congr 1
  exact expect_congr _ fun x => mul_comm _ _

theorem cov_combine {X : Type*} [Fintype X] (P : FiniteLaw X) (r : ℝ) (f g h : X → ℝ) :
    P.covariance (fun x => r*f x+g x) h = r*P.covariance f h+P.covariance g h := by
  unfold covariance
  have h₁ : P.expect (fun x => (r*f x+g x)*h x) =
      r*P.expect (fun x => f x*h x)+P.expect fun x => g x*h x := by
    rw [← expect_mul_left,← expect_add]
    exact expect_congr _ fun x => by ring
  rw [h₁,expect_add,expect_mul_left]
  ring

omit [DecidableEq L] [Nonempty L] in
theorem class_share (c : L) :
    M.prior.weight c/(M.coarsePrior π).weight (π.val c) ∈ Set.Icc (0:ℝ) 1 := by
  have hP := M.coarse_pos π (π.val c)
  have h := Finset.single_le_sum (f := M.part π (π.val c)) (fun a _ => M.part_nonneg π _ a)
    (Finset.mem_univ c)
  have he : M.part π (π.val c) c = M.prior.weight c := by simp [part]
  rw [he] at h
  have h₀ := M.prior.nonneg c
  exact ⟨by positivity,(div_le_one hP).mpr h⟩

omit [Nonempty L] in
/-- The covariance of two labels, in terms of the class and the hidden part of one. -/
theorem label_split (M : SBM L) (π : Grouping L C) (P : FiniteLaw (Labels n L)) (i : Fin n)
    (a : L) (h : Labels n L → ℝ) : P.covariance (labelFn (i,a)) h^2 ≤
      2*P.covariance (indic (classOf π i) (π.val a)) h^2+
        2*P.covariance (hiddenFn M π (i,a)) h^2 := by
  let r := M.prior.weight a/(M.coarsePrior π).weight (π.val a)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := class_share a
  have hs : labelFn (i,a) = fun x : Labels n L =>
      r*indic (classOf π i) (π.val a) x+hiddenFn M π (i,a) x := by
    funext x
    unfold labelFn hiddenFn hideTest indic classOf labelsAt
    ring
  rw [hs,cov_combine]
  let y := P.covariance (indic (classOf π i) (π.val a)) h
  let z := P.covariance (hiddenFn M π (i,a)) h
  have h₁ : (r*y)^2 ≤ y^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1 hr.2)
  change (r*y+z)^2 ≤ 2*y^2+2*z^2
  nlinarith only [h₁,sq_nonneg (r*y-z)]

omit [Nonempty L] in
theorem burden_cover [NeZero n] (M : SBM L) (π : Grouping L C) (P : FiniteLaw (Labels n L)) :
    Side.burden P ≤ (2*Fintype.card L*classCovs π P+2*labelCovs M π P)/(n:ℝ)^2 := by
  let q : ℝ := Fintype.card L
  let e := fun (j : Fin n) (b : L) => indic (labelsAt n j) b
  let y := fun (i j : Fin n) (b : L) (c : C) => P.covariance (indic (classOf π i) c) (e j b)^2
  let z := fun (i j : Fin n) (a b : L) => P.covariance (hiddenFn M π (i,a)) (e j b)^2
  have h₁ (i j : Fin n) : ∑ b, ∑ a, P.covariance (e i a) (e j b)^2 ≤
      2*q*(∑ b, ∑ c, y i j b c)+2*∑ b, ∑ a, z i j a b := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have h₂ (a : L) : P.covariance (e i a) (e j b)^2 ≤ 2*(∑ c, y i j b c)+2*z i j a b := by
      have h₃ := label_split M π P i a (e j b)
      have h₄ : y i j b (π.val a) ≤ ∑ c, y i j b c :=
        Finset.single_le_sum (f := y i j b) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      change P.covariance (e i a) (e j b)^2 ≤ 2*y i j b (π.val a)+2*z i j a b at h₃
      linarith
    apply (Finset.sum_le_sum fun a _ => h₂ a).trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum (s := (Finset.univ : Finset L)) (f := fun a => z i j a b)]
    unfold q
    ring
  have h₂ : ∑ i, ∑ j, ∑ b, ∑ c, y i j b c = classCovs π P := by
    unfold classCovs spreadsOf spreadOf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    unfold y
    rw [cov_swap]
    rfl
  have h₃ : ∑ i, ∑ j, ∑ b, ∑ a, z i j a b = labelCovs M π P := by
    unfold labelCovs spreadsOf spreadOf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  unfold Side.burden dependence
  simp only [expect_uniform,Fintype.card_fin]
  rw [← Finset.sum_div,div_div,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₁ i j).trans_eq
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [h₂,h₃]

/-! ### Energies -/

omit [Nonempty L] in
theorem hidden_energy [NeZero n] (P : FiniteLaw (Labels n L)) :
    energyOf (hiddenFn M π) P ≤ n*inner₂ M π (emp P) ∧
      n*inner₂ M π (emp P) ≤ Fintype.card L*energyOf (hiddenFn M π) P := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h₁ : n*inner₂ M π (emp P) = ∑ i : Fin n, rough M π (SBM.vertex i P)^2 := by
    unfold inner₂
    rw [emp_mean P (f := fun u => rough M π u^2) ((rough_cont M π).pow 2),expect_uniform,
      Fintype.card_fin]
    field_simp
  have h₂ : energyOf (hiddenFn M π) P =
      ∑ i : Fin n, ∑ a, hide M π (SBM.vertex i P).val a^2 := by
    unfold energyOf
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hide_linear]
    congr 1
    exact (msg_sum P (labelsAt n i) (hideTest M π a)).symm
  rw [h₁,h₂,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← hide_rough]
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset L))
      (f := fun a => |hide M π (SBM.vertex i P).val a|) fun _ _ => abs_nonneg _
    simpa only [sq_abs] using h
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← hide_rough]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
      (f := fun a => |hide M π (SBM.vertex i P).val a|)
    simpa only [sq_abs,Finset.card_univ] using h

omit [Nonempty L] in
theorem label_energy (P : FiniteLaw (Labels n L)) :
    energyOf (labelFn (n := n) (L := L)) P ∈ Set.Icc (0:ℝ) n := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · unfold energyOf
    rw [Fintype.sum_prod_type]
    have h (i : Fin n) : ∑ a, P.expect (labelFn (i,a))^2 ≤ 1 := by
      have h₁ : ∑ a, P.expect (labelFn (i,a)) = 1 := by
        rw [← expect_fintype_sum]
        simp only [labelFn,indic_sum,expect_const]
      have h₂ (a : L) : P.expect (labelFn (i,a))^2 ≤ P.expect (labelFn (i,a)) := by
        have h₃ : P.expect (labelFn (i,a)) ∈ Set.Icc (0:ℝ) 1 := indic_unit _ P a
        nlinarith only [h₃.1,h₃.2]
      exact (Finset.sum_le_sum fun a _ => h₂ a).trans_eq h₁
    apply (Finset.sum_le_sum fun i _ => h i).trans_eq
    simp

end Inside
end Visibility

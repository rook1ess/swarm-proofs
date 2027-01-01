module
public import Swarm.Algorithm

@[expose] public section
/-!
An optional certificate route for external solvers. Multipliers on triangle
constraints and one lower bound per oriented edge suffice for this checker.
It is sound; no completeness hypothesis on the certificate format is used.
-/
namespace Fit.Rational
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def primal (L : Finset ℚ) (p : Plan ι) : Prop :=
  (∀ e, ∀ h ∈ L, 0 ≤ p e h) ∧ (∀ e, ∑ h ∈ L, p e h = 1) ∧
  (∀ i j, ∀ h ∈ L, p (i,j) h = p (j,i) h) ∧
  (∀ s ∈ L, ∀ i, sep L p s (i,i) = 0) ∧
  (∀ s ∈ L, ∀ i j k, sep L p s (i,j) ≤ sep L p s (i,k) + sep L p s (k,j))

instance (L : Finset ℚ) (p : Plan ι) : Decidable (primal L p) := by
  unfold primal
  infer_instance

variable {L : Finset ℚ} {p : Plan ι}

omit [Fintype ι] [LinearOrder ι] in
theorem primal_sound (h : primal L p) : Feasible (liftSet L) (liftP p) := by
  obtain ⟨hn,hm,hs,hd,ht⟩ := h
  have nn (e) : ∀ r ∈ liftSet L, 0 ≤ liftP p e r := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    rw [liftP_eq]; exact Rat.cast_nonneg.mpr (hn _ _ ha)
  have eq (e) : ∑ r ∈ liftSet L, liftP p e r = 1 := by
    rw [liftSet,sum_image Rat.cast_injective.injOn]
    simp only [liftP_eq,← Rat.cast_sum,hm,Rat.cast_one]
  have sy (i j) : ∀ r ∈ liftSet L, liftP p (i,j) r = liftP p (j,i) r := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    rw [liftP_eq,liftP_eq,hs _ _ _ ha]
  refine ⟨nn,eq,sy,?_⟩
  intro s hs'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs'
  constructor
  · intro e
    unfold tail
    constructor
    · exact sum_nonneg fun r hr => by split; exact nn _ _ hr; exact le_rfl
    · rw [← eq e]
      exact sum_le_sum fun r hr => by split; exact le_rfl; exact nn _ _ hr
  · intro i; rw [lift_tail,reals,hd u hu,Rat.cast_zero]
  · intro i j
    exact sum_congr rfl fun r hr => by rw [sy i j _ hr]
  · intro i j k
    rw [lift_tail]
    unfold reals
    exact_mod_cast ht u hu i j k

structure Price (ι : Type) where
  i : ι
  j : ι
  k : ι
  s : ℚ
  w : ℚ

def unit (u : ι × ι) (s : ℚ) : Plan ι :=
  fun e h => if e = u then (if s < h then 1 else 0) else 0

def premium : List (Price ι) → Plan ι
  | [] => fun _ _ => 0
  | a :: A => fun e h =>
      a.w * (unit (a.i,a.j) a.s e h - unit (a.i,a.k) a.s e h - unit (a.k,a.j) a.s e h) +
      premium A e h

noncomputable def bill (L : Finset ℚ) (q : Law ι) (c : Plan ι) :=
  ∑ e, ∑ h ∈ L, q e h * (c e h : ℝ)

theorem bill_unit (L : Finset ℚ) (q : Law ι) (u : ι × ι) (s : ℚ) :
    bill L q (unit u s) = tail (liftSet L) q s u := by
  unfold bill tail
  rw [sum_eq_single_of_mem u (mem_univ u),liftSet,sum_image Rat.cast_injective.injOn]
  · exact sum_congr rfl fun h _ => by simp [unit,apply_ite Rat.cast,mul_ite]
  · intro v _ hv; simp [unit,hv]

theorem bill_cons (L : Finset ℚ) (q : Law ι) (a : Price ι) (A : List (Price ι)) :
    bill L q (premium (a::A)) = (a.w:ℝ) *
      (tail (liftSet L) q a.s (a.i,a.j) - tail (liftSet L) q a.s (a.i,a.k) -
      tail (liftSet L) q a.s (a.k,a.j)) + bill L q (premium A) := by
  rw [← bill_unit,← bill_unit,← bill_unit]
  unfold bill
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
  simp only [premium,Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  ring

theorem premium_nonpos {q : Law ι} (hq : Feasible (liftSet L) q) (A : List (Price ι))
    (ha : ∀ a ∈ A, a.s ∈ L ∧ 0 ≤ a.w) : bill L q (premium A) ≤ 0 := by
  induction A with
  | nil => simp [bill,premium]
  | cons a A ih =>
    obtain ⟨hs,hw⟩ := ha a (by simp)
    rw [bill_cons]
    apply add_nonpos _ (ih fun v hv => ha _ (by simp [hv]))
    apply mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr hw)
    linarith only [(hq.semi _ ((mem_lift ..).mpr hs)).tri a.i a.j a.k]

def priceOK (D : Data ι) (L : Finset ℚ) (A : List (Price ι)) (b : Data ι) : Prop :=
  (∀ a ∈ A, a.s ∈ L ∧ 0 ≤ a.w) ∧
  (∀ e, ∀ h ∈ L, b e ≤ (h - D e)^2 + premium A e h)

instance (D : Data ι) (L : Finset ℚ) (A : List (Price ι)) (b : Data ι) :
    Decidable (priceOK D L A b) := by
  unfold priceOK
  infer_instance

def qcost (D : Data ι) (L : Finset ℚ) (p : Plan ι) :=
  ∑ e, ∑ h ∈ L, p e h * (h - D e)^2

omit [LinearOrder ι] in
theorem qcost_eq (D : Data ι) (L : Finset ℚ) (p : Plan ι) :
    (qcost D L p : ℝ) = cost (liftSet L) (reals D) (liftP p) := by
  unfold qcost cost
  rw [Rat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [liftSet,sum_image Rat.cast_injective.injOn]
  simp [reals]

theorem lower_bound {D b : Data ι} {A : List (Price ι)}
    (ha : priceOK D L A b) {q : Law ι} (hq : Feasible (liftSet L) q) :
    ((∑ e, b e : ℚ) : ℝ) ≤ cost (liftSet L) (reals D) q := by
  have hn := premium_nonpos hq A ha.1
  refine le_trans ?_ (add_le_of_nonpos_right (a := cost (liftSet L) (reals D) q) hn)
  rw [Rat.cast_sum,cost,bill,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have he := hq.prob e
  rw [liftSet,sum_image Rat.cast_injective.injOn] at he
  rw [liftSet,sum_image Rat.cast_injective.injOn,← sum_add_distrib,
      ← one_mul (b e : ℝ),← he,sum_mul]
  refine sum_le_sum fun h hh => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hq.nn _ _ ((mem_lift ..).mpr hh))
  unfold reals
  exact_mod_cast ha.2 e h hh

def check (D : Data ι) (p : Plan ι) (A : List (Price ι)) (b : Data ι) : Bool :=
  let E := padded D
  let L := grid D
  decide (primal L p ∧ priceOK E L A b ∧ qcost E L p ≤ ∑ e, b e)

theorem check_optimal (D : Data ι) (p : Plan ι) (A : List (Price ι)) (b : Data ι)
    (h : check D p A b = true) :
    Optimal (grid (reals D)) (padded (reals D)) (liftP p) := by
  unfold check at h
  obtain ⟨hp,ha,hc⟩ := of_decide_eq_true h
  rw [lift_grid,show padded (reals D) = reals (padded D) from funext (lift_pad D)]
  refine ⟨primal_sound hp,fun q hq => ?_⟩
  rw [← qcost_eq]
  exact (Rat.cast_le.mpr hc).trans (lower_bound ha hq)

def certified (D : Data ι) (p : Plan ι) (A : List (Price ι)) (b : Data ι) : Option (Data ι) :=
  if check D p A b then some (roundPlan D p) else none

theorem certified_sound {D U : Data ι} {A : List (Price ι)} {b : Data ι}
    (h : certified D p A b = some U) :
    Computed (reals D) (reals U) ∧ Guarantee (reals D) (reals U) := by
  unfold certified at h
  split at h
  next he =>
    cases h
    exact round_verified D p (check_optimal _ _ _ _ he)
  next => contradiction

#print axioms check_optimal
#print axioms certified_sound
end Fit.Rational
end

module
public import Swarm.Coefficients

@[expose] public section
namespace Fit.Rational
open Finset FM Matrix
variable {α : Type} [DecidableEq α] {S : Finset α} {R : List (Row α)} {z : α → ℚ}

abbrev RowsIdx (S : Finset α) (R : List (Row α)) := Fin R.length ⊕ ↥S

def raw (S : Finset α) (R : List (Row α)) : RowsIdx S R → Row α
  | .inl i => R.get i
  | .inr j => coord j.val

def tight (S : Finset α) (R : List (Row α)) (z : α → ℚ) (i : RowsIdx S R) :=
  if evalQ S z (raw S R i) = 0 then raw S R i else num 0

theorem tight_spec (i : RowsIdx S R) (z : α → ℚ) :
    valR S (realX z) (tight S R z i) = 0 := by
  unfold tight
  split
  next h => rw [← cast_eval,h,Rat.cast_zero]
  next => simp

theorem tight_active (y : α → ℚ) (hy : ∀ i, valR S (realX y) (tight S R z i) = 0) :
    Active S R (realX z) (realX y) := by
  have h (i : RowsIdx S R) (he : valR S (realX z) (raw S R i) = 0) :
      valR S (realX y) (raw S R i) = 0 := by
    rw [← cast_eval,Rat.cast_eq_zero] at he
    simpa only [tight,ite_eq_left he] using hy i
  constructor
  · intro j hj hz
    simpa only [raw,val_coord _ _ hj] using h (.inr ⟨j,hj⟩)
      (by simpa only [raw,val_coord _ _ hj] using hz)
  · intro r hr he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h (.inl i) he

theorem Fits.scaled {d n : ℕ} {q : ℚ} (h : Fits d n q) : Fits 1 n (q * (d:ℚ)) := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨w,by simpa using hw,hc⟩

def lhs (S : Finset α) (R : List (Row α)) (z : α → ℚ) (d : ℕ) :
    Matrix (RowsIdx S R) S ℚ := Matrix.of fun i j => (tight S R z i).c j.val * d
def rhs (S : Finset α) (R : List (Row α)) (z : α → ℚ) (d : ℕ) :
    RowsIdx S R → ℚ := fun i => -((tight S R z i).b * d)

theorem system_iff (S : Finset α) (R : List (Row α)) (z y : α → ℚ) {d : ℕ} (hd : 0 < d) :
    lhs S R z d *ᵥ (fun j : S => y j.val) = rhs S R z d ↔
      ∀ i, valR S (realX y) (tight S R z i) = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← cast_eval,Rat.cast_eq_zero]
  let r := tight S R z i
  have eq : (lhs S R z d *ᵥ (fun j : S => y j.val)) i =
      (∑ j ∈ S, r.c j * y j) * (d:ℚ) := by
    rw [sum_mul,← sum_coe_sort]
    exact sum_congr rfl fun j _ => by simp [lhs,r]; ring
  rw [eq]
  change _ = -(r.b * (d:ℚ)) ↔ r.b + ∑ j ∈ S, r.c j * y j = 0
  have hd' : (d:ℚ) ≠ 0 := by positivity
  rw [← neg_mul,mul_left_inj' hd']
  constructor <;> intro h <;> linarith

theorem vertex_system {d : ℕ} (hd : 0 < d) (hv : Vertex S R (realX z)) :
    ∀ y, lhs S R z d *ᵥ y = rhs S R z d → y = (fun j : S => z j.val) := by
  intro y hy
  let w (a : α) := if h : a ∈ S then y ⟨a,h⟩ else 0
  have hw : (fun j : S => w j.val) = y := by funext j; simp [w]
  have eq := (system_iff S R z w hd).mp (by rw [hw]; exact hy)
  have act := tight_active w eq
  rw [← hw]
  funext j
  exact Rat.cast_injective (hv _ act _ j.property).symm

def solutionBits (m n k : ℕ) := (n + ((m+n) + (k+k)))*n + 1

theorem vertex_size {d k : ℕ} (hd : 0 < d) (hd' : d ≤ 2^k)
    (hb : ∀ r ∈ R, BoundedRow d (2^k) r) (hv : Vertex S R (realX z)) :
    ∃ w : ℕ, 0 < w ∧ w < 2 ^ solutionBits R.length S.card k ∧
      ∀ i ∈ S, Fits w (2 ^ solutionBits R.length S.card k - 1) (z i) := by
  have h (i : RowsIdx S R) : BoundedRow d (2^k) (tight S R z i) := by
    unfold tight
    split
    · cases i with
      | inl j => exact hb _ (R.get_mem j)
      | inr j => exact coord_bound _ hd'
    · exact num_bound (Fits.zero ..)
  obtain ⟨w,hw,hc,hf⟩ := system_bound (lhs S R z d) (rhs S R z d) (fun j : S => z j.val)
    (n := 2^k) (fun i j => ((h i).c _).scaled) (fun i => (h i).b.scaled.neg)
    ((system_iff _ _ _ _ hd).mpr fun i => tight_spec _ _) (vertex_system hd hv)
  simp only [RowsIdx,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at hc hf
  have hm := detCap_lt (R.length+S.card) S.card k
  refine ⟨w,hw,hc.trans_lt hm,fun i hi => (hf ⟨i,hi⟩).weaken ?_⟩
  unfold solutionBits
  omega

#print axioms vertex_size
end Fit.Rational
end

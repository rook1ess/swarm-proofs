module
public import Swarm.BitBounds

@[expose] public section
namespace Fit.Rational
open Finset
variable {ι : Type}

theorem fits_list {d n : ℕ} (l : List ι) (f : ι → ℚ) (h : ∀ i, Fits d n (f i)) :
    Fits d (l.length*n) (l.map f).sum := by
  induction l with
  | nil => exact Fits.zero ..
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (l.length*n)]
    exact (h i).add ih

theorem size_times {d k m : ℕ} {x : ℚ} (h : Fits d (m * 2^k) x)
    (hp : 0 < d) (hd : d ≤ 2^k) : Bits (k + m.size + 1) x := by
  rw [add_assoc]
  apply h.bits hp
  · rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.lt_size_self m).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))) (by positivity)
  · exact hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

variable [Fintype ι]
def positions (L : Finset ℚ) (ι : Type) [Fintype ι] := (univ : Finset (ι × ι)) ×ˢ L
def entry (p : Plan ι) (z : (ι × ι) × ℚ) := p z.1 z.2
def planBits (L : Finset ℚ) (p : Plan ι) := encodingBits (positions L ι) (entry p)
def planDen (L : Finset ℚ) (p : Plan ι) := denom (positions L ι) (entry p)

theorem planDen_le (L : Finset ℚ) (p : Plan ι) : planDen L p ≤ 2 ^ (2 * planBits L p) :=
  (denom_bound ..).trans (Nat.pow_le_pow_right (by decide) (by unfold planBits; omega))

theorem sep_fit (L : Finset ℚ) (p : Plan ι) (s : ℚ) (e) :
    Fits (planDen L p) (L.card * 2 ^ (2 * planBits L p)) (sep L p s e) := by
  apply fits_sum
  intro h hh
  split
  · exact fits_common (positions L ι) (entry p) (e,h) (mem_product.mpr ⟨mem_univ _,hh⟩)
  · exact Fits.zero ..

theorem sep_bits (L : Finset ℚ) (p : Plan ι) (s : ℚ) (e) :
    Bits (2 * planBits L p + L.card.size + 1) (sep L p s e) :=
  size_times (sep_fit L p s e) (denom_pos ..) (planDen_le L p)

/-- Common denominator bound for the actual merge test. It also applies
to any prefix of either list and does not require feasibility of p. -/
theorem rect_bits (a b : List ι) (L : Finset ℚ) (p : Plan ι) (s : ℚ) :
    Bits (2 * planBits L p + (a.length * b.length * L.card).size + 1)
      (rectQ a b (sep L p s)) := by
  refine size_times ?_ (denom_pos (positions L ι) (entry p)) (planDen_le L p)
  rw [mul_assoc,mul_assoc]
  exact fits_list _ _ fun i => fits_list _ _ fun j => sep_fit L p s (i,j)

omit [Fintype ι] in
theorem cap_bits (a b : List ι) : Bits ((a.length * b.length).size + 4) (capQ a b) := by
  have h : Fits 12 (a.length * b.length) (capQ a b) := by
    refine ⟨↑(a.length*b.length : ℕ),?_,by rw [Int.natAbs_natCast]⟩
    unfold capQ; push_cast; ring
  apply h.bits (by decide)
  · exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact lt_of_lt_of_le (by decide : 12 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))

theorem cluster_size {P : Forest ι} (h : Partition P) {a} (ha : a ∈ P) :
    a.length ≤ Fintype.card ι := by
  classical
  rw [← List.toFinset_card_of_nodup (h.nd _ ha)]
  exact card_le_univ _

#print axioms sep_bits
#print axioms rect_bits
#print axioms cap_bits
end Fit.Rational
end

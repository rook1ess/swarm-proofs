module
public import Swarm.Counts

@[expose] public section
namespace Fit.Rational
open Finset

/-- A common, possibly unreduced denominator and a bound for the numerator. -/
def Fits (d n : ℕ) (q : ℚ) := ∃ z : ℤ, q * (d:ℚ) = z ∧ z.natAbs ≤ n
def Bits (k : ℕ) (q : ℚ) := q.num.natAbs.size ≤ k ∧ q.den.size ≤ k

variable {d n k m : ℕ} {q r : ℚ}

theorem Fits.zero (d n : ℕ) : Fits d n 0 := ⟨0,by simp⟩
theorem Fits.one (d : ℕ) : Fits d d 1 := ⟨d,by simp⟩
theorem Fits.weaken (h : Fits d n q) (hn : n ≤ m) : Fits d m q := by
  obtain ⟨z,hz,ha⟩ := h; exact ⟨z,hz,ha.trans hn⟩
theorem Fits.add (h : Fits d n q) (g : Fits d m r) : Fits d (n+m) (q+r) := by
  obtain ⟨u,hu,ha⟩ := h
  obtain ⟨v,hv,hb⟩ := g
  exact ⟨u+v,by rw [add_mul,hu,hv,Int.cast_add],(Int.natAbs_add_le ..).trans (Nat.add_le_add ha hb)⟩
theorem Fits.sub (h : Fits d n q) (g : Fits d m r) : Fits d (n+m) (q-r) := by
  obtain ⟨u,hu,ha⟩ := h
  obtain ⟨v,hv,hb⟩ := g
  exact ⟨u-v,by rw [sub_mul,hu,hv,Int.cast_sub],(Int.natAbs_sub_le ..).trans (Nat.add_le_add ha hb)⟩
theorem Fits.sq (h : Fits d n q) : Fits (d^2) (n^2) (q^2) := by
  obtain ⟨u,hu,ha⟩ := h
  refine ⟨u*u,?_,?_⟩
  · rw [Nat.cast_pow,← mul_pow,hu,Int.cast_mul,pow_two]
  · rw [Int.natAbs_mul,pow_two]; exact Nat.mul_le_mul ha ha
theorem Fits.enlarge (h : Fits d n q) (m : ℕ) : Fits (m*d) (m*n) q := by
  obtain ⟨u,hu,ha⟩ := h
  refine ⟨m*u,?_,?_⟩
  · push_cast; rw [← hu]; ring
  · rw [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ ha

theorem Fits.bounds (h : Fits d n q) (hd : 0 < d) : q.num.natAbs ≤ n ∧ q.den ≤ d := by
  obtain ⟨z,hz,ha⟩ := h
  have he : Rat.divInt z (d:ℤ) = q := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← hz,mul_div_cancel_right₀ _ (by positivity)]
  have hd' : q.den ≤ d := by
    rw [← he,Rat.den_divInt,ite_eq_right (by omega : (d:ℤ) ≠ 0),Int.natAbs_natCast]
    exact Nat.div_le_self ..
  have he' : (q.num.natAbs : ℚ) ≤ (z.natAbs : ℚ) := by
    have eq (a : ℤ) : (a.natAbs:ℚ) = |(a:ℚ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [eq,eq,← q.mul_den_eq_num,← hz,abs_mul,abs_mul,
      abs_of_nonneg (a := (q.den:ℚ)) (by positivity),abs_of_nonneg (a := (d:ℚ)) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (abs_nonneg _)
  exact ⟨(show q.num.natAbs ≤ z.natAbs by exact_mod_cast he').trans ha,hd'⟩

theorem Fits.bits (h : Fits d n q) (hd : 0 < d) (hn : n < 2 ^ k) (hd' : d < 2 ^ k) :
    Bits k q :=
  ⟨Nat.size_le.mpr (lt_of_le_of_lt (h.bounds hd).1 hn),
    Nat.size_le.mpr (lt_of_le_of_lt (h.bounds hd).2 hd')⟩

theorem Fits.tick_bound (h : Fits d n q) (g : Fits d n r) (hk : k ≤ 20) :
    Fits (20*d) (20*n) (tick q r k) := by
  obtain ⟨u,hu,ha⟩ := h
  obtain ⟨v,hv,hb⟩ := g
  refine ⟨↑(20-k : ℕ)*u + (k:ℤ)*v,?_,?_⟩
  · unfold tick
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_sub hk,← hu,← hv]
    push_cast; ring
  · apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)).trans
    rw [← add_mul,Nat.sub_add_cancel hk]

variable {α : Type}

theorem fits_sum (S : Finset α) (f : α → ℚ) (h : ∀ i ∈ S, Fits d n (f i)) :
    Fits d (S.card*n) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Fits.zero ..
  | @insert a S ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,add_mul,one_mul,add_comm (S.card*n)]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

def denom (S : Finset α) (f : α → ℚ) := ∏ i ∈ S, (f i).den

def encodingBits (S : Finset α) (f : α → ℚ) :=
  ∑ i ∈ S, ((f i).num.natAbs.size + (f i).den.size)

theorem denom_pos (S : Finset α) (f : α → ℚ) : 0 < denom S f :=
  prod_pos fun _ _ => Rat.den_pos _

theorem denom_bound (S : Finset α) (f : α → ℚ) :
    denom S f ≤ 2 ^ encodingBits S f := by
  unfold denom encodingBits
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem fits_common (S : Finset α) (f : α → ℚ) (i) (hi : i ∈ S) :
    Fits (denom S f) (2 ^ (2 * encodingBits S f)) (f i) := by
  have hm : (f i).num.natAbs ≤ 2 ^ encodingBits S f := by
    apply (Nat.lt_size_self _).le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_add_right ..).trans (single_le_sum (f := fun j =>
      (f j).num.natAbs.size + (f j).den.size) (fun _ _ => Nat.zero_le _) hi)
  obtain ⟨a,ha⟩ : (f i).den ∣ denom S f := dvd_prod_of_mem _ hi
  have hl : a ≤ 2 ^ encodingBits S f := by
    have := denom_bound S f
    rw [ha] at this
    exact (Nat.le_mul_of_pos_left _ (f i).den_pos).trans this
  refine ⟨(f i).num*a,?_,?_⟩
  · rw [ha,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]
  · rw [Int.natAbs_mul,Int.natAbs_natCast,two_mul,pow_add]
    exact Nat.mul_le_mul hm hl

#print axioms Fits.bits
#print axioms fits_common
end Fit.Rational
end

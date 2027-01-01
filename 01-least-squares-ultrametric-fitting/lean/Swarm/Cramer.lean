module
public import Swarm.SumBits
public import Swarm.Vertex

@[expose] public section
namespace Fit.Rational
open Finset Matrix
variable {n m : ℕ} {p q : ℚ}

theorem Fits.neg (h : Fits 1 n p) : Fits 1 n (-p) := by
  obtain ⟨z,hz,ha⟩ := h
  exact ⟨-z,by rw [neg_mul,hz,Int.cast_neg],by rwa [Int.natAbs_neg]⟩

theorem Fits.prod (h : Fits 1 n p) (g : Fits 1 m q) : Fits 1 (n*m) (p*q) := by
  obtain ⟨z,hz,ha⟩ := h
  obtain ⟨w,hw,hb⟩ := g
  simp only [Nat.cast_one,mul_one] at hz hw
  exact ⟨z*w,by simp [hz,hw],by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb⟩

theorem fits_product {α : Type} (S : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ S, Fits 1 n (f i)) : Fits 1 (n ^ S.card) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Fits.one 1
  | @insert a S ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact (h _ (mem_insert_self ..)).prod (ih fun _ hi => h _ (mem_insert_of_mem hi))

theorem ratio_fit {a b : ℤ} (h : p * (a:ℚ) = b) :
    Fits a.natAbs b.natAbs p := by
  unfold Fits
  rw [show (a.natAbs:ℚ) = |(a:ℚ)| by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
  rcases le_total 0 (a:ℚ) with ha | ha
  · exact ⟨b,by rwa [abs_of_nonneg ha],le_rfl⟩
  · exact ⟨-b,by rw [abs_of_nonpos ha,mul_neg,h,Int.cast_neg],by simp⟩

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem det_bound (A : Matrix I I ℚ) (h : ∀ i j, Fits 1 n (A i j)) :
    Fits 1 ((Fintype.card I).factorial * n ^ Fintype.card I) A.det := by
  rw [Matrix.det_apply,← Fintype.card_perm,← card_univ,← card_univ (α := I)]
  refine fits_sum _ _ fun σ _ => ?_
  have t := fits_product (n := n) univ (fun i => A (σ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · rw [e,one_smul]; exact t
  · rw [e,Units.smul_def]; simpa using t.neg

/-- The denominator is common to all coordinates. -/
theorem cramer_bound (A : Matrix I I ℚ) (b x : I → ℚ)
    (ha : ∀ i j, Fits 1 n (A i j)) (hb : ∀ i, Fits 1 n (b i))
    (he : A *ᵥ x = b) (hinj : Function.Injective A.mulVec) :
    let M := (Fintype.card I).factorial * n ^ Fintype.card I
    ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ ∀ i, Fits d M (x i) := by
  have hd : A.det ≠ 0 := ((A.isUnit_iff_isUnit_det).mp
    (mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  obtain ⟨z,hz,hz'⟩ := det_bound A ha
  simp only [Nat.cast_one,mul_one] at hz
  have zn : z ≠ 0 := by intro h; simp [h] at hz; exact hd hz
  have C : A.cramer b = A.det • x := by
    rw [← he,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  refine ⟨z.natAbs,Int.natAbs_pos.mpr zn,hz',fun i => ?_⟩
  have h := congrFun C i
  rw [cramer_apply,Pi.smul_apply,smul_eq_mul,hz,mul_comm] at h
  obtain ⟨w,hw,hw'⟩ := det_bound (A.updateCol i b) (n := n) (by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact ha _ _)
  simp only [Nat.cast_one,mul_one] at hw
  exact (ratio_fit (h.symm.trans hw)).weaken hw'

omit [DecidableEq I] in
theorem gram_inj (A : Matrix J I ℚ) (x : I → ℚ)
    (hu : ∀ y, A *ᵥ y = A *ᵥ x → y = x) :
    Function.Injective (Aᵀ * A).mulVec := by
  intro y z h
  have e : (Aᵀ * A) *ᵥ (y - z) = 0 := by rw [mulVec_sub,h,sub_self]
  have hz : A *ᵥ (y - z) = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [← vecMul_transpose,← dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,e,dotProduct_zero]
  have eq := hu (y-z+x) (by rw [mulVec_add,hz,zero_add])
  exact sub_eq_zero.mp ((add_left_inj x).mp (eq.trans (zero_add x).symm))

def detCap (m n H : ℕ) := n.factorial * (m * (H*H))^n

theorem system_bound (A : Matrix J I ℚ) (b : J → ℚ) (x : I → ℚ)
    (ha : ∀ i j, Fits 1 n (A i j)) (hb : ∀ i, Fits 1 n (b i)) (he : A *ᵥ x = b)
    (hu : ∀ y, A *ᵥ y = b → y = x) :
    let M := detCap (Fintype.card J) (Fintype.card I) n
    ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ ∀ i, Fits d M (x i) := by
  apply cramer_bound (n := Fintype.card J * (n*n)) (Aᵀ * A) (Aᵀ *ᵥ b) x
  · intro i j
    rw [Matrix.mul_apply,← card_univ]
    exact fits_sum _ _ fun k _ => (ha k i).prod (ha k j)
  · intro i
    rw [← card_univ]
    exact fits_sum _ _ fun k _ => (ha k i).prod (hb k)
  · rw [← mulVec_mulVec,he]
  · exact gram_inj A x (fun y e => hu y (e.trans he))

theorem detCap_lt (m n k : ℕ) :
    detCap m n (2^k) < 2 ^ ((n + (m + (k+k)))*n + 1) := by
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [pow_mul,pow_add,pow_add,pow_add,mul_pow]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left
    (show n < 2^n from Nat.lt_two_pow_self).le _)) (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (show m < 2^m from Nat.lt_two_pow_self).le) _)

#print axioms system_bound
#print axioms detCap_lt
end Fit.Rational
end

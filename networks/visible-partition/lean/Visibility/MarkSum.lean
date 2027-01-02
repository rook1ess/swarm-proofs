module
public import Visibility.SymmetricMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Finset

theorem pois_next (t : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ) * pois t (n+1) = t * pois t n := by
  unfold pois
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have h : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

namespace MarkTest
variable {L : Type*} [Fintype L] {M : SBM L} (F : MarkTest M) (x y : M.Domain) (r : Portion)
    (s h : ℝ)

theorem one_blend (m₀ : Law L) (n : ℕ) :
    (F.push (M.blend r y x).val).one m₀ n =
      (1-r.val) * (F.push y.val).one m₀ n + r.val * (F.push x.val).one m₀ n := by
  have he (v : Children L n) : (F.push (M.blend r y x).val).F n v =
      (1-r.val)*(F.push y.val).F n v + r.val*(F.push x.val).F n v :=
    M.blend_eval r y x ((F.cont _).comp (prepend_cont.comp (continuous_id.prodMk continuous_const)))
  unfold one
  simp only [he]
  rw [integral_add ((compact_int ((F.push y.val).cont n)).const_mul _)
    ((compact_int ((F.push x.val).cont n)).const_mul _),integral_const_mul,integral_const_mul]

def diagTerm (n : ℕ) := ∑ p ∈ antidiagonal n,
  pois s p.1 * (pois h p.2 * F.two x.val y.val p.1 p.2)

theorem diag_next (n : ℕ) :
    ((n+1:ℕ):ℝ) * F.diagTerm x y s h (n+1) =
    s * (F.push x.val).diagTerm x y s h n + h * (F.push y.val).diagTerm x y s h n := by
  let f := fun p : ℕ × ℕ => pois s p.1 * (pois h p.2 * F.two x.val y.val p.1 p.2)
  have eq : ((n+1:ℕ):ℝ) * F.diagTerm x y s h (n+1) =
      (∑ p ∈ antidiagonal (n+1), (p.1:ℝ)*f p) +
      ∑ p ∈ antidiagonal (n+1), (p.2:ℝ)*f p := by
    rw [← Finset.sum_add_distrib,diagTerm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← add_mul,← Nat.cast_add,mem_antidiagonal.mp hp]
  rw [eq,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero,zero_mul,zero_add,diagTerm,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro p _
    simp only [f,F.two_left]
    rw [← mul_assoc,pois_next]
    ring
  · apply Finset.sum_congr rfl
    intro p _
    simp only [f,F.two_right]
    rw [mul_left_comm,← mul_assoc _ (pois h (p.2+1)),pois_next]
    ring

theorem split_pois (hr : (s+h)*r.val = s) (n : ℕ) :
    pois (s+h) n * F.one (M.blend r y x).val n = F.diagTerm x y s h n := by
  induction n generalizing F with
  | zero =>
    have he : F.one (M.blend r y x).val 0 = F.one x.val 0 := by
      have h0 : draws (M.blend r y x).val 0 = draws x.val 0 := by
        unfold draws
        congr 1
        funext i
        exact Fin.elim0 i
      rw [one,one,h0]
    have h' : pois (s+h) 0 = pois s 0 * pois h 0 := by
      simpa using (pois_add s h 0).symm
    simp [he,F.zero x.val y.val,diagTerm,h',mul_assoc]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)
    rw [← mul_assoc,pois_next,F.diag_next,← ih,← ih,F.one_next,F.one_blend]
    have hr' : (s+h)*(1-r.val) = h := by linarith
    rw [mul_assoc, mul_add, mul_left_comm (pois (s+h) n) (1-r.val),
      mul_left_comm (pois (s+h) n) r.val,mul_add,← mul_assoc,hr',← mul_assoc (s+h),hr,add_comm]

end MarkTest
end Visibility

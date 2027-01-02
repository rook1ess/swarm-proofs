module
public import Visibility.BitMask

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

def averaged (W : Y → Score n) (R : FiniteLaw Y) : Score n :=
  fun g i => ⟨R.expect (fun y => (W y g i).val),
    abs_le.mp (abs_expect_le R fun y => score_le (W y) g i)⟩

omit [Fintype L] in
theorem averaged_sum (W : Y → Score n) (R : FiniteLaw Y) (x : Sample n L) :
    R.expect (fun y => signedSum f (W y) x) = signedSum f (averaged W R) x := by
  simp only [averaged,signedSum,expect_sum,expect_mul_right]

variable (M : SBM L) {D : ℕ}

def exposureBound (M : SBM L) (f : L → ℝ) (t ε : ℝ) (D n : ℕ) :=
  ∀ S : Finset (Fin n), D*S.card ≤ n →
    ∀ W : Labels n L → Score n, reads S W →
    (M.joint n t).expect (fun z => correlation f (W z.1) z) ≤ ε

theorem fixed_mask (hn : 0 < (n:ℝ)) (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (he : 0 < ε)
    (h : exposureBound M f t ε D n) (z : Bits n) (W : Bits n → Score n) (α : ℝ) :
    (M.joint n t).expect (fun u => (draw α f z u.1).expect fun y => signedSum f (W y) u) ≤
      n*ε+B*D*(slots z).card := by
  let V := fun x => averaged W (draw α f z x)
  have hv : reads (slots z) V :=
    fun x y hxy => congrArg (averaged W) (local_draw α f z x y hxy)
  have hi (u : Sample n L) :
      (draw α f z u.1).expect (fun y => signedSum f (W y) u) ≤
      (n:ℝ)*correlation f (V u.1) u := by
    rw [averaged_sum,correlation,abs_div,abs_of_pos hn,mul_div_cancel₀ _ hn.ne']
    exact le_abs_self _
  apply (expect_mono _ hi).trans
  rw [expect_mul_left]
  by_cases hz : D*(slots z).card ≤ n
  · exact (mul_le_mul_of_nonneg_left (h _ hz _ hv) hn.le).trans
      (le_add_of_nonneg_right (by positivity))
  have h' : (n:ℝ) ≤ D*((slots z).card:ℝ) := by exact_mod_cast (not_le.mp hz).le
  have h₀ := expect_mono (M.joint n t) fun u => corr_bound hB.le hf (V u.1) u
  rw [expect_const] at h₀
  nlinarith [mul_le_mul_of_nonneg_left h₀ hn.le,mul_le_mul_of_nonneg_left h' hB.le,
    mul_pos hn he]

theorem random_mask (hn : 0 < (n:ℝ)) (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (he : 0 < ε)
    (h : exposureBound M f t ε D n) (ha : Allowed α f) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (W : Bits n → Score n) :
    (M.joint n t).expect (fun u =>
      (((test (ha.thin hp)).column n).kernel u.1).expect fun y => signedSum f (W y) u) ≤
    n*(ε+B*D*p) := by
  simp only [mix_formula ha hp]
  rw [swap_expect]
  exact (expect_mono _ fun z => fixed_mask M hn hB hf he h z W α).trans_eq (by
    rw [expect_add,expect_const,expect_mul_left,expected_slots hp];ring)

end NoisyBit
end Visibility

module

public import Astra.ReplaceOne

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

theorem pois_shift {t r : ℝ} {f : ℕ → ℝ} (hf : HasSum (fun k => pois t k * f k) r) :
    HasSum (fun k => pois t k * (k*f (k-1))) (t*r) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero,Nat.add_sub_cancel]
  convert hf.mul_left t using 1
  funext k
  rw [← mul_assoc,mul_comm (pois t (k+1)),pois_step,mul_assoc]

theorem pois_fact_second (t : ℝ) :
    HasSum (fun k : ℕ => pois t k * (k*(k-1 : ℝ))) (t^2) := by
  have h := pois_shift (f := fun i => (i:ℝ)) (pois_mean t)
  rw [← sq] at h
  convert h using 1
  funext k
  cases k <;> simp

theorem pois_sandwich {t x y : ℝ} (ht : 0 ≤ t) {f g : ℕ → ℝ}
    (hf : HasSum (fun k => pois t k * f k) x) (hg : HasSum (fun k => pois t k * g k) y)
    (h : ∀ k, |f k| ≤ g k) : |x| ≤ y := by
  apply abs_le.mpr
  constructor
  · exact hasSum_le (fun k => by
      simp only [← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (h k)).1 (pois_nonneg ht k)) hg.neg hf
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (abs_le.mp (h k)).2 (pois_nonneg ht k)) hf hg

namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] (S : Sym L)
  {M a : ℝ} {A B D : Balanced L}

def localValue (M : ℝ) (A : Balanced L) (f : C(Msg L,ℝ)) :=
  S.ψ M A.val + ∫ x, f x ∂S.BP M A.val

theorem local_sum (hM : 0 ≤ M) (A : Balanced L) (f : C(Msg L,ℝ)) :
    HasSum (fun k => pois M k * S.game A f k) (S.localValue M A f) := by
  simpa only [one_mul] using! S.payoff_sum hM A.property 1 f

theorem local_replace (h : Extra M a A B D) {f : C(Msg L,ℝ)} (hf : S.RegularTest f) :
    |S.localValue M B f - S.localValue M A f -
      a*(S.localValue M A (S.evalStep D.val f) - S.localValue M A f)| ≤
        a^2*S.markBound := by
  let d := S.evalStep D.val f
  let u := fun k => S.game B f k - S.game A f k
  let v := fun k => S.game A d k - S.game A f k
  let x := S.localValue M B f - S.localValue M A f
  let y := S.localValue M A d - S.localValue M A f
  have hs := S.local_sum h.pos.le
  have hu : HasSum (fun k => pois M k * u k) x := by
    simpa only [u,x,mul_sub] using (hs B f).sub (hs A f)
  have hv : HasSum (fun k => pois M k * v k) y := by
    simpa only [v,y,mul_sub] using (hs A d).sub (hs A f)
  have hz : HasSum (fun k : ℕ => pois M k * (M^2*u k - a*M*k*v (k-1))) (M^2*(x-a*y)) := by
    convert (hu.mul_left (M^2)).sub ((pois_shift hv).mul_left (a*M)) using 1
    · funext k; ring
    · ring
  have hh : HasSum (fun k : ℕ => pois M k * (a^2*k*(k-1 : ℝ)*S.markBound))
      (M^2*(a^2*S.markBound)) := by
    convert (pois_fact_second M).mul_left (a^2*S.markBound) using 1
    · funext k; ring
    · ring
  have he := pois_sandwich h.pos.le hz hh (fun k => S.game_linear_error h k hf)
  rw [abs_mul,abs_of_nonneg (sq_nonneg M)] at he
  exact le_of_mul_le_mul_left he (pow_pos h.pos 2)

end Sym
end Astra

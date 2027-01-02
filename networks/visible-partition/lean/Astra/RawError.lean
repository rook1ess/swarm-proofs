module

public import Astra.RawStep

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

theorem pois_power_second (M h : ℝ) :
    HasSum (fun k : ℕ => pois M k * (k*(k-1 : ℝ)*h^k))
      (M^2*(Real.exp (M*h-M)*h^2)) := by
  have hv := pois_shift (f := fun k => k*h^k) (pois_power_mean M h)
  convert hv.mul_right h using 1
  · funext k
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring
  · ring

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {M a c : ℝ} {A B D : Law L} (h : RawExtra M a A B D)
    {f : C(Msg L,ℝ)} (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c)

include hc hf h in
theorem raw_factorial (k : ℕ) :
    |M^2*(S.response B f k - S.response A f k) -
      a*M*k*(S.response A (S.transfer D f) (k-1) - S.response A f (k-1))| ≤
    a^2*k*(k-1 : ℝ)*S.upper^k*(2*c) := by
  have hh := (one_pos.trans_le S.upper_ge).le
  induction k generalizing c f with
  | zero => simp [response_zero]
  | succ k ih =>
    let d := S.transfer D f
    let b := S.transfer A f
    have h₁ : |M^2*(S.response B b k - S.response A b k) -
        a*M*k*(S.response A d k - S.response A f k)| ≤
        a^2*k*(k-1 : ℝ)*S.upper^k*(2*(S.upper*c)) := by
      cases k with
      | zero => simp [response_zero]
      | succ k =>
        have he := ih (mul_nonneg hh hc) (S.transfer_cap hc hf A)
        rw [Nat.succ_sub_one,← S.transfer_swap A D] at he
        unfold b d
        rw [S.response_succ A (S.transfer D f),S.response_succ A f]
        exact he
    have h₂ := S.raw_bound h hc hf k
    have h₃ := S.raw_bound h (mul_nonneg hh hc) (S.transfer_cap hc hf D) k
    have h₄ : |a * (M*(S.response B d k-S.response A d k) - M*(S.response B f k-S.response A f k))| ≤
        a*(a*k*S.upper^k*(2*(S.upper*c))+a*k*S.upper^k*(2*(S.upper*c))) := by
      rw [abs_mul,abs_of_nonneg h.nonneg]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₃ (h₂.trans ?_))) h.nonneg
      have := h.nonneg
      gcongr
      exact le_mul_of_one_le_left hc S.upper_ge
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ S.upper k]
    have hr := congrArg (fun z => M*z) (S.raw_rec h f k)
    dsimp only [d,b] at *
    rcases abs_le.mp h₁ with ⟨h₅,h₆⟩
    rcases abs_le.mp h₄ with ⟨h₇,h₈⟩
    apply abs_le.mpr
    constructor <;> linarith only [hr,h₅,h₆,h₇,h₈]

def slotFee (M : ℝ) := Real.exp (M*S.upper-M)*S.upper^2*2

include hc hf h in
theorem raw_replace :
    |S.readValue M B f - S.readValue M A (S.slot a D f)| ≤ a^2*S.slotFee M*c := by
  let d := S.transfer D f
  let u := fun k => S.response B f k - S.response A f k
  let v := fun k => S.response A d k - S.response A f k
  let x := S.readValue M B f - S.readValue M A f
  let y := S.readValue M A d - S.readValue M A f
  have hs := S.read_sum h.pos.le
  have hu : HasSum (fun k => pois M k * u k) x := by
    simpa only [u,x,mul_sub] using (hs B f).sub (hs A f)
  have hv : HasSum (fun k => pois M k * v k) y := by
    simpa only [v,y,mul_sub] using (hs A d).sub (hs A f)
  have hz : HasSum (fun k : ℕ => pois M k * (M^2*u k - a*M*k*v (k-1))) (M^2*(x-a*y)) := by
    convert (hu.mul_left (M^2)).sub ((pois_shift hv).mul_left (a*M)) using 1
    · funext k; ring
    · ring
  have hh : HasSum (fun k : ℕ => pois M k * (a^2*k*(k-1 : ℝ)*S.upper^k*(2*c)))
      (M^2*(a^2*S.slotFee M*c)) := by
    convert (pois_power_second M S.upper).mul_left (a^2*(2*c)) using 1
    · funext k; ring
    · unfold slotFee; ring
  have he := pois_sandwich h.pos.le hz hh (fun k => S.raw_factorial h hc hf k)
  rw [abs_mul,abs_of_nonneg (sq_nonneg M)] at he
  have hr : S.readValue M A (S.slot a D f) = a*S.readValue M A d + (1-a)*S.readValue M A f :=
    S.read_linear h.pos.le A _ _ d.continuous f.continuous _ _
  rw [hr,show S.readValue M B f-(a*S.readValue M A d+(1-a)*S.readValue M A f) = x-a*y by
    unfold x y; ring]
  exact le_of_mul_le_mul_left he (pow_pos h.pos 2)

end Sym
end Astra

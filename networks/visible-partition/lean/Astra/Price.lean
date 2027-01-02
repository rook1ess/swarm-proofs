module

public import Astra.ProductPost
public import Astra.WindowOrder

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory Function

variable {L Y V : Type*} [Fintype L] [Nontrivial L] [Fintype Y] [Fintype V]
    {n : ℕ} [NeZero n]

def unitRate (n : ℕ) := (1:ℝ)/n

theorem unitRate_pos (n : ℕ) [NeZero n] : 0 < unitRate n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact one_div_pos.mpr hn

theorem unitRate_le (n : ℕ) [NeZero n] : unitRate n ≤ 1 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact (div_le_one (by linarith : 0 < (n:ℝ))).mpr hn

def ticket (n : ℕ) [NeZero n] (D : Balanced L) : Balanced L :=
  ⟨lawMean (coin (unitRate n)) (fun b => if b then D.val else trivialLaw L),
    lawMean_centered _ _ (fun b => by cases b; exact trivial_centered; exact D.property)⟩

theorem ticket_int (D : Balanced L) {f : Msg L → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(ticket n D).val.toMeasure) =
      unitRate n*(∫ x, f x ∂D.val.toMeasure) + (1-unitRate n)*f (origin L) := by
  unfold ticket
  simp only [lawMean_int _ _ hf]
  rw [coin_mean ⟨(unitRate_pos n).le,unitRate_le n⟩]
  change _ + (1-unitRate n)*(∫ x, f x ∂Measure.dirac (origin L)) = _
  rw [integral_dirac]; rfl

namespace Sym
variable (S : Sym L) (D : Direction L Y) (f : C(Msg L,ℝ))

def charge (n : ℕ) [NeZero n] :=
  S.evalStep (ticket n ⟨D.law,D.law_centered⟩).val f

theorem charge_eq (x : Msg L) :
    S.charge D f n x = f x + unitRate n*(S.evalStep D.law f x - f x) := by
  unfold charge
  rw [eval_integral,ticket_int _
    (show Continuous (fun y => Λ (S.link x y) + S.advanceTest f x y) from
      (S.log_link_cont x).add (S.advanceTest_right f x)),S.eval_integral,
    advanceTest,link_origin,Λ_one,zero_add,one_mul,revise_trivial]
  simp only
  ring

theorem charge_reg (hf : S.RegularTest f) : S.RegularTest (S.charge D f n) :=
  S.regular_next _ hf

end Sym

def Prices (B : Signal (Labels n L) V) (f : C(Msg L,ℝ)) :=
  ∀ p : Fin n → FiniteLaw L, B.cost (pi p) = ∑ i, f (p i).message

variable [DecidableEq L] (S : Sym L) (D : Direction L Y)

omit [Nontrivial L] [NeZero n] [DecidableEq L] in
theorem site_total (p : Fin n → FiniteLaw L) (f : C(Msg L,ℝ))
    (i : Fin n) (x : Msg L) :
    ∑ j, f (update p i (asPrior x) j).message =
      (∑ j, f (p j).message) + (f x - f (p i).message) := by
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [update_self]; rfl
  · intro j _ h; rw [update_of_ne h,sub_self]
  · simp

theorem Prices.add {B : Signal (Labels n L) V} {f : C(Msg L,ℝ)} (hf : Prices B f) :
    Prices (B.both (D.mark S n)) (S.charge D f n) := by
  intro p
  rw [Signal.cost_both_comm,Signal.cost_both,D.pi_after,D.mark_cost,Sym.coupling,empirical_int]
  simp only [pi_site,hf _,site_total]
  let C := ∑ j, f (p j).message
  have he (i : Fin n) :
      D.base.expect (fun y => S.link (p i).message (D.msg y) *
        (C + (f (S.revise (p i).message (D.msg y)) - f (p i).message))) =
      C + (S.transfer D.law f (p i).message - f (p i).message) := by
    have h₀ := S.link_mean D.law_centered (p i).message
    rw [Direction.law,atoms_int] at h₀
    change _ = C+((∫ y, S.advanceTest f (p i).message y ∂D.law.toMeasure)-_)
    rw [Direction.law,atoms_int]
    simp only [mul_add,mul_sub,expect_add,expect_sub,expect_mul_right,h₀,one_mul,Sym.advanceTest]
  change _ + (uniform (Fin n)).expect (fun i => D.base.expect (fun y =>
    S.link (p i).message (D.msg y) *
      (C + (f (S.revise (p i).message (D.msg y)) - f (p i).message)))) = _
  simp only [he,expect_add,expect_sub,expect_const,Sym.charge_eq,Sym.eval_eq,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_sub_distrib,expect_uniform,Fintype.card_fin]
  unfold C unitRate Sym.probe
  ring

end Astra

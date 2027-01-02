module

public import Astra.PairControl

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

namespace FiniteLaw
variable {X : Type*} [Fintype X] (p : FiniteLaw X)
  (f g : X → X → ℝ) {I : Type*}

def spread := p.expect fun x => p.expect fun y => f x y^2

theorem spread_add : p.spread (fun x y => f x y + g x y) ≤ 2*(p.spread f+p.spread g) := by
  have he (x y : X) : (f x y+g x y)^2 ≤ 2*(f x y^2+g x y^2) := by
    nlinarith [sq_nonneg (f x y-g x y)]
  refine (p.expect_mono fun x => p.expect_mono (he x)).trans_eq ?_
  simp only [expect_mul_left,expect_add,spread]

theorem spread_scale (b : ℝ) :
    p.spread (fun x y => b*f x y) = b^2*p.spread f := by
  simp only [spread,mul_pow,expect_mul_left]

theorem spread_sum (s : Finset I) (h : I → X → X → ℝ) {v : ℝ}
    (hb : ∀ i ∈ s, p.spread (h i) ≤ v) :
    p.spread (fun x y => ∑ i ∈ s, h i x y) ≤ (s.card:ℝ)^2*v := by
  apply (p.expect_mono fun x => p.expect_mono fun y =>
      sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => h i x y)).trans
  simp only [expect_mul_left]
  have he (x : X) : p.expect (fun y => ∑ i ∈ s, h i x y^2) =
      ∑ i ∈ s, p.expect (fun y => h i x y^2) :=
    p.expect_finset_sum s (fun i y => h i x y^2)
  simp_rw [he]
  rw [expect_finset_sum _ s (fun i x => p.expect (fun y => h i x y^2)),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Finset.sum_const,nsmul_eq_mul] using! Finset.sum_le_sum hb

theorem spread_abs (h : X → ℝ) :
    p.spread (fun x y => |h x-h y|) = 2*p.covariance h h := by
  simp only [spread,sq_abs]
  simp only [sq,difference_product]

theorem spread_noise (r : X → ℝ) : p.spread (fun x y => r x+r y) ≤
    4*p.expect (fun x => r x^2) := by
  apply (p.spread_add (fun x _ => r x) (fun _ y => r y)).trans_eq
  simp only [spread,expect_const]
  ring

end FiniteLaw

namespace Sym
variable {L X : Type} [Fintype L] [Fintype X]
    (S : Sym L) (p : FiniteLaw X) (m : X → Law L)

def fluctuation (f : Msg L → ℝ) :=
  p.covariance (fun x => evalLaw (m x) f) (fun x => evalLaw (m x) f)

def testCount (F : Finset (Direction L Bool)) := 4*((qreal L)^2+(F.card:ℝ)^2)

theorem total_spread (F : Finset (Direction L Bool)) {V : ℝ}
    (hc : ∀ a, fluctuation p m (fun u => u.val a) ≤ V)
    (hp : ∀ R ∈ F, fluctuation p m (S.probe R.law) ≤ V) :
    p.spread (fun x y => S.testsTotal (gapEval (m x) (m y)) F) ≤ testCount F*V := by
  simp only [testsTotal,gap_const,abs_zero,zero_add]
  let H (f : Msg L → ℝ) (x y : X) := |gapEval (m x) (m y) f|
  have hs f : p.spread (H f) = 2*fluctuation p m f := p.spread_abs (fun i => evalLaw (m i) f)
  have h1 := p.spread_sum Finset.univ (fun a : L => H (fun u => u.val a))
    (v := 2*V) (fun a _ => by rw [hs]; exact mul_le_mul_of_nonneg_left (hc a) (by norm_num))
  have h2 := p.spread_sum F (fun R => H (S.probe R.law))
    (v := 2*V) (fun R hR => by rw [hs]; exact mul_le_mul_of_nonneg_left (hp R hR) (by norm_num))
  apply (p.spread_add _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [Finset.card_univ,testCount,qreal]
  ring

end Sym
end Astra

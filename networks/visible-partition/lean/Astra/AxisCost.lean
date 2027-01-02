module

public import Astra.ChordKL

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory
variable {L : Type} [Fintype L] (S : Sym L)

theorem cross_axis (x y u v : Msg L) (h : 0 < chordSq x y) (g : 0 < chordSq u v) :
    S.crossDet x y u v = Real.sqrt (chordSq x y)*Real.sqrt (chordSq u v)*
      S.axisPair (x,along x y h) (u,along u v g) := by
  let a := Real.sqrt (chordSq x y)
  let b := Real.sqrt (chordSq u v)
  let i := along x y h
  let j := along u v g
  have h₁ : a*(∑ k, i.val k*u.val k) = (∑ k, y.val k*u.val k)-(∑ k, x.val k*u.val k) := by
    simp only [a,i,Finset.mul_sum,← mul_assoc,along_eq,sub_mul,Finset.sum_sub_distrib]
  have h₂ : b*(∑ k, x.val k*j.val k) = (∑ k, x.val k*v.val k)-(∑ k, x.val k*u.val k) := by
    simp only [b,j,Finset.mul_sum,mul_left_comm (Real.sqrt _),along_eq,mul_sub,Finset.sum_sub_distrib]
  have h₃ : a*b*(∑ k, i.val k*j.val k) =
      ((∑ k, y.val k*v.val k)-(∑ k, x.val k*v.val k))-
        ((∑ k, y.val k*u.val k)-(∑ k, x.val k*u.val k)) := by
    rw [Finset.mul_sum]
    simp_rw [fun k => mul_mul_mul_comm a b (i.val k) (j.val k)]
    simp only [a,b,i,j,along_eq,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have he : S.crossDet x y u v = S.strength*(S.link x u*(a*b*(∑ k, i.val k*j.val k)) -
      S.strength*(a*(∑ k, i.val k*u.val k))*(b*(∑ k, x.val k*j.val k))) := by
    rw [h₁,h₂,h₃]
    unfold crossDet strength link
    ring
  rw [he]
  unfold axisPair a b i j
  ring

variable [Nontrivial L]
def blockCost := 4*S.upper^3/(S.strength*S.lower/2)^2

theorem blockCost_pos : 0 < S.blockCost := by
  have := one_pos.trans_le S.upper_ge
  have := S.strength_pos
  have := S.lower_pos
  unfold blockCost; positivity

theorem near_axis (x y u v : Msg L) (h : 0 < chordSq x y) (g : 0 < chordSq u v)
    (he : S.strength*S.lower/2 ≤ S.axisPair (x,along x y h) (u,along u v g)) :
    chordSq x y*chordSq u v ≤ S.blockCost*S.crossRem x y u v := by
  have ht : 0 < S.strength*S.lower/2 := half_pos (mul_pos S.strength_pos S.lower_pos)
  have hh := S.cross_lower x y u v
  rw [S.cross_axis x y u v h g,mul_pow,mul_pow,Real.sq_sqrt h.le,Real.sq_sqrt g.le] at hh
  rw [blockCost,div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht 2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le he 2) (mul_pos h g).le).trans hh

theorem crossRem_nonneg (x y u v : Msg L) : 0 ≤ S.crossRem x y u v := by
  have := one_pos.trans_le S.upper_ge
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (S.cross_lower x y u v)) (by positivity)

omit [Nontrivial L] in
theorem diff_chord (μ ν : Law L) :
    HasChord (fun x => S.probe ν x - S.probe μ x) (fun x y => gapEval ν μ (S.rem x y)) := by
  have hh (x y : Msg L) : gapEval ν μ (S.rem x y) =
      (S.probe ν y - S.probe ν x - linearTest (S.tangent ν x) y) -
      (S.probe μ y - S.probe μ x - linearTest (S.tangent μ x) y) := by
    rw [gapEval,rem_eval,rem_eval]
  refine ⟨(S.probe_cont ν).sub (S.probe_cont μ),fun x => by simp [hh,tangent_zero],?_⟩
  intro x
  refine ⟨fun i => 1*(S.tangent ν x i-S.tangent μ x i)+(S.probe ν x-S.probe μ x),fun y => ?_⟩
  rw [hh,linear_combo,linear_diff]
  ring

end Astra.Sym

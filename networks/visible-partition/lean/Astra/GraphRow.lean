module

public import Astra.EdgeRow
public import Astra.MarkRow

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw Signal Binary

theorem Model.abs_edge {n : ℕ} {L : Type*} [Fintype L] (M : Model L)
    {h : ℝ} (hw : Bounded (M.weights n) h) (hh : 0 < h)
    (x : Labels n L) (e : Edge n) (a : L) :
    ∑ j, |M.weights n (update x j a) e-M.weights n x e| ≤ 2*h := by
  let z (i j : Fin n) := if i = j then h else 0
  have hz i j : 0 ≤ z i j := by unfold z; split <;> first | exact hh.le | exact le_rfl
  have hb j : |M.weights n (update x j a) e-M.weights n x e| ≤ z e.val.1 j+z e.val.2 j := by
    have hx := hw x e
    have hu := hw (update x j a) e
    have hd : |M.weights n (update x j a) e-M.weights n x e| ≤ h :=
      abs_le.mpr ⟨by linarith [hx.2,hu.1],by linarith [hx.1,hu.2]⟩
    by_cases h₁ : e.val.1 = j
    · exact hd.trans (by rw [h₁,show z j j = h by simp [z]]; exact le_add_of_nonneg_right (hz _ _))
    by_cases h₂ : e.val.2 = j
    · exact hd.trans (by rw [h₂,show z j j = h by simp [z]]; exact le_add_of_nonneg_left (hz _ _))
    simp only [weights,update_of_ne h₁,update_of_ne h₂,sub_self,abs_zero]
    exact add_nonneg (hz _ _) (hz _ _)
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j).trans_eq
  simp [Finset.sum_add_distrib,z,two_mul]

theorem Model.trial_row {n : ℕ} [NeZero n] {L : Type*} [Fintype L] (M : Model L)
    {t l h : ℝ} (s : Small (t/n) h) (hw : Bounded (M.weights n) h)
    (hl : 0 < l) (hb : M.Limits l h) : (signal s hw).ExpRow (4*t*(h^2/l)) := by
  intro x a i
  let w := M.weights n
  let u j := update x j a
  let b e := 2*(t/n)/l* |w (u i) e-w x e| *(2*h)
  let f (e : Edge n) (j : Fin n) := factor (t/n) (w x e) (w (u i) e) (w (u j) e)
  have ht := s.pos
  have hh := s.hpos
  have hf (e) : rowNorm (f e) ≤ Real.exp (b e) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [rowNorm,add_comm]
    apply add_le_add _ le_rfl
    have he j : |f e j-1| ≤ (2*(t/n)/l* |w (u i) e-w x e|)* |w (u j) e-w x e| :=
      abs_factor hl (M.bounded_weights hb x e) _ _ s
    apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (M.abs_edge hw hh x e a) (by positivity)
  simp only [cross_trial]
  apply (row_prod Finset.univ f b hf).trans
  apply Real.exp_le_exp.mpr
  unfold b
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have ha := abs_star M hw hh x i a (x i)
  rw [update_eq_self] at ha
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 2*(t/n)/l by positivity)) (show 0 ≤ 2*h by positivity)).trans_eq
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  field_simp
  ring

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {n : ℕ} [NeZero n] {t : ℝ} (s : Small (t/n) S.upper)

theorem graph_row : (S.graphSignal s).ExpRow (4*t*S.rowCost) :=
  S.model.trial_row s (S.bounded n) S.lower_pos S.model_limits

end Sym
end Astra

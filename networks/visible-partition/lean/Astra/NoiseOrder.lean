module

public import Astra.Garble

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory

namespace Direction
variable {L Y : Type*} [Fintype L] [Fintype Y] [Nonempty L]
  (D : Direction L Y)

/-- Posterior sampling conditional on the result of the noisy label. -/
def decode (a : L) : FiniteLaw Y where
  weight y := D.base.weight y * (qreal L * (D.msg y).val a)
  nonneg y := mul_nonneg (D.base.nonneg y) (mul_nonneg (qpos L).le ((D.msg y).property.1 a))
  total := by
    have hh := D.balanced a
    rw [atoms_int] at hh
    change D.base.expect (fun y => qreal L * (D.msg y).val a) = 1
    rw [expect_mul_left,hh,mul_inv_cancel₀ (qpos L).ne']

def decoder (n : ℕ) (z : Fin n × L) : FiniteLaw (Fin n × Y) where
  weight v := if z.1 = v.1 then (D.decode z.2).weight v.2 else 0
  nonneg _ := by split; exact nonneg _ _; exact le_rfl
  total := by simp [Fintype.sum_prod_type,total]

variable [DecidableEq L] (S : Sym L)

def noisy (n : ℕ) [NeZero n] := (noisyLabel L).mark S n

theorem noisy_lr {n : ℕ} [NeZero n] (x : Labels n L) (i : Fin n) (a : L) :
    (noisy S n).lr x (i,a) = W S.r (x i) a := by
  change S.row (x i) (vertex a) = W S.r (x i) a
  simp [Sym.row,vertex,W,C,eq_comm]

theorem decode_eq (b : L) (y : Y) :
    ∑ a, (uniform L).weight a * S.row b (vertex a) * (D.decode a).weight y =
      D.base.weight y * S.row b (D.msg y) := by
  have he : ∑ a, (D.msg y).val a * S.row b (vertex a) = S.row b (D.msg y) := by
    have hf (a : L) : S.row b (vertex a) = S.row a (vertex b) := by simp [Sym.row,vertex,eq_comm]
    simp only [hf,← S.link_rows]
    rw [S.link_comm,S.vertex_link]
  rw [← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (qreal L)⁻¹ * _ * (D.base.weight y * (qreal L * _)) = _
  have h := qpos L
  field_simp

theorem mark_garbled (n : ℕ) [NeZero n] :
    Garbled (D.mark S n).send (noisy S n).send := by
  refine ⟨D.decoder n,?_⟩
  intro x
  apply ext_weight
  rintro ⟨j,y⟩
  simp only [output,expect,Signal.send,noisy,noisyLabel,mark,decoder,FiniteLaw.bind,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    mul_assoc,← Finset.mul_sum]
  have he := D.decode_eq S (x j) y
  simp only [mul_assoc] at he
  rw [he]

end Direction
namespace Signal
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {K : Signal X Y} {R : Signal X Z} (p : FiniteLaw X)

theorem gain_swap (K : Signal X Y) (R : Signal X Z) :
    p.after K.send R.cost - R.cost p = p.after R.send K.cost - K.cost p := by
  have he := K.cost_both_comm R p
  rw [cost_both,cost_both] at he
  linarith

theorem copies_garble (h : Garbled K.send R.send) {F : FiniteLaw X → ℝ}
    (hf : HasSupport F) (k : ℕ) :
    p.after (K.copies k).send F ≤ p.after (R.copies k).send F := by
  induction k generalizing p with
  | zero =>
    apply le_of_eq
    apply after_equiv _ _ _ (Equiv.ofUnique _ _)
    · intro y; simp [copies,pi]
    · intro x y; simp [copies]
  | succ k ih =>
    rw [copies_after,copies_after]
    exact (p.after_garble h (after_preserves hf _)).trans (expect_mono _ fun _ => ih _)

theorem gain_dominate (h : Garbled K.send R.send) (k : ℕ) :
    p.after (K.copies k).send K.cost - K.cost p ≤
      p.after (R.copies k).send R.cost - R.cost p := by
  refine (sub_le_sub (copies_garble p h K.cost_support k) (le_refl (K.cost p))).trans ?_
  rw [gain_swap p (R.copies k) K,gain_swap p (R.copies k) R]
  exact sub_le_sub (p.after_garble h (R.copies k).cost_support) le_rfl

end Signal
end Astra

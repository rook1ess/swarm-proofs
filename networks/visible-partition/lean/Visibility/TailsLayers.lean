module
public import Visibility.TailsStable

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! One and two layers of marks are compared with the same predictions. This is
the finite inequality behind `SBM.stable_layers`. -/

set_option linter.unusedSectionVars false

namespace Tails
open Pin Real Side MarkFlow
variable {L C : Type*} [Fintype L] [Fintype C] [Nonempty C] [DecidableEq C] {n : ℕ} (φ : L → C)
  {Ω Z : Type*} [Fintype Ω] [Fintype Z] {P : FiniteLaw (Labels n L)}
  (A : Side (Labels n L) Ω) (E : Side (Labels n L) Z)
  {z v N δ η s : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1)

/-- The predictions of the labels while a thin layer is revealed. -/
def guesses (P : FiniteLaw (Labels n L)) (w : Ω × (Fin n → C ⊕ Unit)) :
    Fin n → FiniteLaw (Labels n L) :=
  before (fun i : Fin n => (thin φ hz).atLabel i) (P.posterior A.kernel w.1) w.2

/-- The price of the concentration of the likelihood. -/
def slack (N η s : ℝ) := N*s+η/s

theorem thin_pair {g : (Ω × (Fin n → C ⊕ Unit)) × Z → ℝ}
    (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1)
    (ha : exp (-η) ≤ (P.output
      ((A.append ((thin φ hz).column n)).append E).kernel).expect g)
    (h₀ : Light P A N δ) (h₁ : Light P (A.append ((thin φ hz).column n)) N δ)
    (h₂ : Light P ((A.append ((thin φ hz).column n)).append E) N δ)
    (h₃ : Light P (((A.append ((thin φ hz).column n)).append E).append
      ((thin φ hv).column n)) N δ) (hs : 0 < s) (hs' : s ≤ δ) :
    z*(MarkFlow.scale C^2/4)*
      (P.output ((A.append ((thin φ hz).column n)).append E).kernel).expect
        (fun w => g w*far φ (P.posterior
          ((A.append ((thin φ hz).column n)).append E).kernel w)
            (guesses φ A hz P w.1)) ≤
      (P.output ((A.append ((thin φ hz).column n)).append E).kernel).expect g*
        (z/v*(condition ((A.append ((thin φ hz).column n)).append E).kernel
          ((thin φ hv).column n).info P+2*slack N η s)-
          condition A.kernel ((thin φ hz).column n).info P+
          (2*slack N η s+slack (n*2) η s)) := by
  let T := (thin φ hz).column n
  let V := (thin φ hv).column n
  let D := (A.append T).append E
  let O := P.output D.kernel
  let m := O.expect g
  have b₁ := backward (B := 1) A (fun i : Fin n => (thin φ hz).atLabel i) E hg ha h₀ h₁
    one_pos (fun i Q y => Side.score_le ((thin φ hz).atLabel i) Q
      (fun x y => thin_direct φ hz (x i) y) y) hs hs'
  have b₂ := forward D V hg ha h₂ h₃ hs hs'
  have e₁ : O.expect (fun w => g w*∑ i, ((thin φ hz).atLabel i).info
      (P.posterior D.kernel w)) = z*O.expect (fun w => g w*supply φ (P.posterior D.kernel w)) := by
    rw [← expect_mul_left]
    refine expect_congr _ fun w => ?_
    rw [thin_sum]
    ring
  have e₂ : v*O.expect (fun w => g w*supply φ (P.posterior D.kernel w)) ≤
      O.expect (fun w => g w*V.info (P.posterior D.kernel w)) := by
    rw [← expect_mul_left]
    refine expect_mono _ fun w => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (thin_lower φ hv _) (hg w).1
  have e₃ : z*(MarkFlow.scale C^2/4)*O.expect (fun w => g w*far φ (P.posterior D.kernel w)
      (guesses φ A hz P w.1)) ≤ O.expect (fun w => g w*missed A
        (fun i : Fin n => (thin φ hz).atLabel i) E P w) := by
    rw [← expect_mul_left]
    refine expect_mono _ fun w => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hg w).1
    rw [far,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => prediction_gap φ hz _ _ i
  have e₄ : z*O.expect (fun w => g w*supply φ (P.posterior D.kernel w)) ≤
      m*(z/v*(condition D.kernel V.info P+2*slack N η s)) := by
    have h := mul_le_mul_of_nonneg_left (e₂.trans b₂) (div_pos hz.1 hv.1).le
    rw [← mul_assoc,div_mul_cancel₀ _ hv.1.ne'] at h
    exact h.trans_eq (by unfold m slack;ring)
  change _ ≤ m*(z/v*(condition D.kernel V.info P+2*slack N η s)-condition A.kernel T.info P+
    (2*slack N η s+slack (n*2) η s))
  have b₃ : m*(condition A.kernel T.info P-(2*slack N η s+slack (n*2) η s))+
      O.expect (fun w => g w*missed A
        (fun i : Fin n => (thin φ hz).atLabel i) E P w) ≤
      O.expect (fun w => g w*∑ i, ((thin φ hz).atLabel i).info
        (P.posterior D.kernel w)) := by
    refine Eq.trans_le ?_ b₁
    unfold slack
    rw [show (n:ℝ)*(2*1^2)*s = n*2*s by ring]
    rfl
  rw [e₁] at b₃
  have e₅ : m*(z/v*(condition D.kernel V.info P+2*slack N η s)-condition A.kernel T.info P+
      (2*slack N η s+slack (n*2) η s)) = m*(z/v*(condition D.kernel V.info P+2*slack N η s))-
      m*(condition A.kernel T.info P-(2*slack N η s+slack (n*2) η s)) := by ring
  rw [e₅]
  linarith

theorem slack_nonneg (hN : 0 ≤ N) (hη : 0 ≤ η) (hs : 0 < s) : 0 ≤ slack N η s :=
  add_nonneg (mul_nonneg hN hs.le) (div_nonneg hη hs.le)

/-- The posteriors with and without a further observation are close under a weight
of the data, up to the change of the information per mark. -/
theorem layers_gap {g : (Ω × (Fin n → C ⊕ Unit)) × Z → ℝ}
    (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1)
    (ha : exp (-η) ≤ (P.output
      ((A.append ((thin φ hz).column n)).append E).kernel).expect g)
    (h₀ : Light P A N δ) (h₁ : Light P (A.append ((thin φ hz).column n)) N δ)
    (h₂ : Light P ((A.append ((thin φ hz).column n)).append E) N δ)
    (h₃ : Light P (((A.append ((thin φ hz).column n)).append E).append
      ((thin φ hv).column n)) N δ)
    (h₄ : Light P ((A.append ((thin φ hz).column n)).append
      ((thin φ hv).column n)) N δ) (hs : 0 < s) (hs' : s ≤ δ) {c : ℝ}
    (hE : ∀ Q, E.info Q ≤ c) :
    z*(MarkFlow.scale C^2/4)*
      (P.output ((A.append ((thin φ hz).column n)).append E).kernel).expect
        (fun w => g w*far φ (P.posterior
          ((A.append ((thin φ hz).column n)).append E).kernel w)
            (fun _ => P.posterior (A.append ((thin φ hz).column n)).kernel w.1)) ≤
      (P.output ((A.append ((thin φ hz).column n)).append E).kernel).expect g*
        (2*(z/v*(2*condition A.kernel ((thin φ hv).column n).info P+2*(z*n)+c+
          4*slack N η s)-2*condition A.kernel ((thin φ hz).column n).info P+
          2*(2*slack N η s+slack (n*2) η s))) := by
  let T := (thin φ hz).column n
  let V := (thin φ hv).column n
  let B := A.append T
  let D := B.append E
  let D' := B.append (empty (Labels n L))
  let O := P.output D.kernel
  let m := O.expect g
  let κ := z*(MarkFlow.scale C^2/4)
  have hκ : 0 ≤ κ := mul_nonneg hz.1.le (by positivity)
  let g₁ := fun w => ((P.posterior B.kernel w).output E.kernel).expect fun e => g (w,e)
  let g' := fun w : (Ω × (Fin n → C ⊕ Unit)) × Unit => g₁ w.1
  have hg' (w) : g' w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨expect_nonneg _ fun e => (hg _).1,(expect_mono _ fun e => (hg _).2).trans_eq
      (expect_const _ _)⟩
  have hm : (P.output D'.kernel).expect g' = m :=
    (split_first B (empty _) P g₁).trans (split_expect B E P g).symm
  have hb (f : Ω × (Fin n → C ⊕ Unit) → ℝ) :
      (P.output D'.kernel).expect (fun w => g' w*f w.1) = O.expect fun w => g w*f w.1 := by
    refine (split_first B (empty _) P fun w => g₁ w*f w).trans ?_
    refine Eq.trans (expect_congr _ fun w => ?_) (split_expect B E P fun w => g w*f w.1).symm
    exact (expect_mul_right _ _ _).symm
  have b₂ := thin_pair φ A E hz hv hg ha h₀ h₁ h₂ h₃ hs hs'
  have b₁ := thin_pair φ A (empty _) hz hv hg' (by
      change exp (-η) ≤ (P.output D'.kernel).expect g'
      rw [hm]
      exact ha) h₀ h₁ (h₁.iso (Iso.unit B)) (h₄.iso ((Iso.unit B).prod (Iso.refl V))) hs hs'
  have e₁ : (P.output D'.kernel).expect
      (fun w => g' w*far φ (P.posterior D'.kernel w) (guesses φ A hz P w.1)) =
      O.expect (fun w => g w*far φ (P.posterior B.kernel w.1) (guesses φ A hz P w.1)) := by
    rw [← hb fun w => far φ (P.posterior B.kernel w) (guesses φ A hz P w)]
    refine expect_congr _ fun w => ?_
    rw [show P.posterior D'.kernel w = P.posterior B.kernel w.1 from (Iso.unit B).post P w]
  have e₂ : condition D'.kernel V.info P = condition B.kernel V.info P :=
    (Iso.unit B).condition_eq P _
  change κ*(P.output D'.kernel).expect (fun w => g' w*far φ (P.posterior D'.kernel w)
    (guesses φ A hz P w.1)) ≤ (P.output D'.kernel).expect g'*(z/v*(condition D'.kernel V.info P+
      2*slack N η s)-condition A.kernel T.info P+(2*slack N η s+slack (n*2) η s)) at b₁
  rw [e₁,hm,e₂] at b₁
  change κ*O.expect (fun w => g w*far φ (P.posterior D.kernel w) (guesses φ A hz P w.1)) ≤
    m*(z/v*(condition D.kernel V.info P+2*slack N η s)-condition A.kernel T.info P+
      (2*slack N η s+slack (n*2) η s)) at b₂
  have j₁ : condition B.kernel V.info P ≤ condition A.kernel V.info P+z*n :=
    late_info A T V P (thin_upper φ hz)
  have j₂ : condition D.kernel V.info P ≤ condition A.kernel V.info P+z*n+c :=
    (late_info B E V P hE).trans (add_le_add j₁ le_rfl)
  have hm₀ : 0 ≤ m := expect_nonneg _ fun w => (hg w).1
  have hr : 0 ≤ z/v := div_nonneg hz.1.le hv.1.le
  change κ*O.expect (fun w => g w*far φ (P.posterior D.kernel w)
    fun _ => P.posterior B.kernel w.1) ≤ m*(2*(z/v*(2*condition A.kernel V.info P+2*(z*n)+c+
      4*slack N η s)-2*condition A.kernel T.info P+2*(2*slack N η s+slack (n*2) η s)))
  have h₅ : O.expect (fun w => g w*far φ (P.posterior D.kernel w)
      fun _ => P.posterior B.kernel w.1) ≤
      2*O.expect (fun w => g w*far φ (P.posterior D.kernel w) (guesses φ A hz P w.1))+
      2*O.expect (fun w => g w*far φ (P.posterior B.kernel w.1) (guesses φ A hz P w.1)) := by
    rw [← expect_mul_left,← expect_mul_left,← expect_add]
    refine expect_mono _ fun w => ?_
    have := mul_le_mul_of_nonneg_left (far_triangle φ (P.posterior D.kernel w)
      (P.posterior B.kernel w.1) (guesses φ A hz P w.1)) (hg w).1
    linarith
  have h₆ := mul_le_mul_of_nonneg_left h₅ hκ
  have h₇ : z/v*(condition D.kernel V.info P+2*slack N η s)+
      z/v*(condition B.kernel V.info P+2*slack N η s) ≤
      z/v*(2*condition A.kernel V.info P+2*(z*n)+c+4*slack N η s) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hr
  have h₈ := mul_le_mul_of_nonneg_left h₇ hm₀
  simp only [mul_add,mul_sub] at b₁ b₂ h₆ h₈ ⊢
  linarith

end Tails
end Visibility

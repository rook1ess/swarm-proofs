module
public import Swarm.Eliminate

@[expose] public section
namespace Fit.FM
open Finset
variable {α : Type} [DecidableEq α]

def support (t : α) (ks : List α) := insert t ks.toFinset

def solve (t : α) : List α → List (Row α) → α → ℚ
  | [], R => extend t ∅ R 0
  | j :: ks, R => extend j (support t ks) R (solve t ks (project j R))

theorem base_min {t : α} {R : List (Row α)} {y : α → ℝ} (h : Valid {t} R y) :
    Valid {t} R (realX (extend t ∅ R 0)) ∧ realX (extend t ∅ R 0) t ≤ y t := by
  have hp := project_valid (j := t) (S := ∅) (by simp) h
  have hp' : Valid ∅ (project t R) (realX 0) := by
    simpa [Valid,valR] using hp
  refine ⟨extend_valid (by simp) hp',?_⟩
  have he : realX (extend t ∅ R 0) t = (lower t ∅ R 0 : ℝ) := by simp [realX,extend]
  rw [he]
  rcases (lower_spec t ∅ R 0).2.2 with hz | ⟨r,hr,hc,hz⟩
  · rw [hz]; exact h.1 _ (mem_singleton_self _)
  · have g := h.2 _ hr
    simp only [valR,sum_singleton,sum_empty,add_zero] at hz g
    exact le_of_mul_le_mul_left (by linarith only [g,hz]) hc

/-- For any real feasible comparison point, the solver returns a rational
feasible point with no larger objective coordinate t. No strict feasibility
or boundedness assumption is needed. -/
theorem solve_spec {t : α} (ks : List α) (R : List (Row α)) (y : α → ℝ)
    (ht : t ∉ ks) (hd : ks.Nodup) (hy : Valid (support t ks) R y) :
    Valid (support t ks) R (realX (solve t ks R)) ∧ realX (solve t ks R) t ≤ y t := by
  induction ks generalizing R with
  | nil =>
    simp only [support,List.toFinset_nil,insert_empty_eq,solve] at hy ⊢
    exact base_min hy
  | cons j ks ih =>
    simp only [List.mem_cons,not_or] at ht
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    have hne : j ∉ support t ks := by simp [support,hj,Ne.symm ht.1]
    have hs : support t (j :: ks) = insert j (support t ks) := by
      simp only [support,List.toFinset_cons,insert_comm t j]
    rw [hs] at hy ⊢
    obtain ⟨hp,ho⟩ := ih _ ht.2 hd (project_valid hne hy)
    rw [solve]
    refine ⟨extend_valid hne hp,?_⟩
    simpa only [realX,extend,Function.update_of_ne ht.1] using ho

#print axioms solve_spec
end Fit.FM
end

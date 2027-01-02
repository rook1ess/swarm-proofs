module
public import Visibility.Empirical

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin GraphKL Astra.Binary

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
  {n m : ℕ} [NeZero n] {b d : ℝ}

def labelsAt (n : ℕ) (i : Fin n) (x : Labels n L) := x i

def emp (Q : FiniteLaw (Labels n L)) := empirical (uniform (Fin n)) (labelsAt n) Q

def localH (m : ℕ) (Q : FiniteLaw (Labels n L)) :=
  randomPins (uniform (Fin n)) (labelsAt n) m (fun P => M.H (emp P)) Q

def pinnedH (t : ℝ) (m n : ℕ) [NeZero n] :=
  (M.law n t).expect fun g => M.localH m (M.post t g)

omit [DecidableEq L] in
theorem two_sided_bound :
    ∃ d b : ℝ, 0 < d ∧ 1 ≤ b ∧ ∀ a c, M.kernel a c ∈ Set.Icc d b := by
  have : Nonempty L := M.inhabited
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (Finset.univ : Finset (L × L))
    (fun x => M.kernel x.1 x.2) Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := M.bound
  exact ⟨_,max 1 b,M.positive a.1 a.2,le_max_left _ _,fun i j =>
    ⟨ha (i,j) (Finset.mem_univ _),(hb _ _).trans (le_max_right _ _)⟩⟩

omit [DecidableEq L] [NeZero n] in
theorem edge_box (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) :
    GraphKL.Box (M.weights n) d b := fun _ _ => hw _ _

omit [DecidableEq L] in
theorem remove_diagonal (Q : FiniteLaw (Labels n L)) (hd : 0 < d) (hb : 1 ≤ b)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) :
    |edgeInfo (M.weights n) Q / (n:ℝ)^2 - infoPairs (uniform (Fin n)) (labelsAt n) Q M| ≤
      (2*b+1)^2/(2*n) := by
  let F := fun (i j : Fin n) => Λ (Q.expect (fun x => M.kernel (x i) (x j)))
  have hs (i j : Fin n) : F i j = F j i := congrArg Λ (expect_congr Q fun x => M.symmetric _ _)
  have hu (i : Fin n) : |F i i| ≤ (2*b+1)^2 :=
    lambda_range hd hb (mean_range Q hd hb (fun x => hw (x i) (x i)))
  have hb' : |∑ i, F i i| ≤ (n:ℝ)*(2*b+1)^2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hu i).trans_eq (by simp))
  have he : infoPairs (uniform (Fin n)) (labelsAt n) Q M =
      (2*edgeInfo (M.weights n) Q + ∑ i, F i i) / (n:ℝ)^2 / 2 := by
    change ((uniform (Fin n)).expect fun i => (uniform (Fin n)).expect fun j => F i j) / 2 = _
    simp only [expect_uniform,Fintype.card_fin,← Finset.sum_div]
    rw [edge_sum _ hs]
    change ((2*edgeInfo (M.weights n) Q + ∑ i, F i i) / n / n / 2) = _
    ring
  rw [he]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have eq (x y : ℝ) : x/(n:ℝ)^2 - (2*x+y)/n^2/2 = -y/(2*n^2) := by field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 2*n^2)]
  exact (div_le_div_of_nonneg_right hb' (by positivity)).trans_eq (by field_simp)

def samplingCost (b d : ℝ) (m n : ℕ) :=
  (2*b+1)^2 / (2*n) + width d b * b / 2 * ((Fintype.card L:ℝ) / Real.sqrt m)

theorem sampled_error (Q : FiniteLaw (Labels n L)) (hd : 0 < d) (hb : 1 ≤ b)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m) :
    |randomPins (uniform (Fin n)) (labelsAt n) m (edgeInfo (M.weights n)) Q / (n:ℝ)^2 -
       M.localH m Q| ≤ samplingCost (L := L) b d m n := by
  let p := uniform (Fin n)
  let V := labelsAt (L := L) n
  let c := width d b * b / 2
  let a := (2*b+1)^2/(2*n:ℝ)
  let F := fun P => ((n:ℝ)^2)⁻¹ * edgeInfo (M.weights n) P - M.H (emp P)
  let G := fun P => a + c * defect p V P
  have h (P) : |F P| ≤ G P := by
    unfold F G
    rw [← div_eq_inv_mul]
    exact (abs_sub_le _ (infoPairs p V P M) _).trans
      (add_le_add (M.remove_diagonal P hd hb hw) (empirical_error p V P M hd hb hw))
  have hl := pins_mono p V Q m (F := F) (G := G) (fun P => (abs_le.mp (h P)).2)
  have hu := pins_mono p V Q m (F := fun P => -1 * F P) (G := G)
    (fun P => by dsimp only; rw [neg_one_mul]; linarith [(abs_le.mp (h P)).1])
  rw [pins_mul,neg_one_mul] at hu
  have h' : |randomPins p V m F Q| ≤ randomPins p V m G Q :=
    abs_le.mpr ⟨neg_le.mp hu,hl⟩
  unfold F G at h'
  rw [pins_sub,pins_mul,← div_eq_inv_mul,pins_add,pins_const _ _ _ _ hm,pins_mul] at h'
  have hcp : 0 ≤ c := by
    have hbp := zero_lt_one.trans_le hb
    have := width_pos hd hbp
    unfold c; positivity
  exact h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect_small p V Q m) hcp))

end SBM
end Visibility

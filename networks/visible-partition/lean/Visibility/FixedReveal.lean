module
public import Visibility.ExposeList

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Reindex
variable {L : Type*} {n : ℕ} (e : Equiv.Perm (Fin n))

def rotate (W : Labels n L → Score n) (x : Labels n L) : Score n :=
  fun g i => W ((labels L e).symm x) ((graph e).symm g) (e.symm i)

theorem rotate_reads {S T : Finset (Fin n)} {W : Labels n L → Score n} (hw : reads S W)
    (h : ∀ i ∈ S, e i ∈ T) : reads T (rotate e W) := by
  intro x y he
  have he' : W ((labels L e).symm x) = W ((labels L e).symm y) :=
    hw _ _ fun i hi => he (e i) (h i hi)
  unfold rotate
  rw [he']

theorem rotate_corr (W : Labels n L → Score n) (f : L → ℝ) (x : Labels n L) (g : Graph n) :
    correlation f (rotate e W (labels L e x)) (labels L e x,graph e g) =
      correlation f (W x) (x,g) := by
  unfold correlation signedSum
  congr 2
  symm
  apply Fintype.sum_equiv e
  intro i
  simp only [rotate,Equiv.symm_apply_apply,labels_apply]

end Pin

namespace SBM
open Reindex Pin
variable {L : Type*} [Fintype L] (M : SBM L) {n m : ℕ} (t : ℝ) (f : L → ℝ)

def exposedSq (W : Labels n L → Score n) :=
  (M.joint n t).expect fun z => correlation f (W z.1) z ^ 2

theorem rotate_sq (W : Labels n L → Score n) (e : Equiv.Perm (Fin n)) :
    M.exposedSq t f (rotate e W) = M.exposedSq t f W := by
  rw [exposedSq,exposedSq,Model.joint,expect_bind,expect_bind]
  have h : Aligned (labels L e) (M.iid n) (M.iid n) := M.iid_perm e
  apply h.eval
  intro x
  have hg : Aligned (graph e) (M.channel t x) (M.channel t (labels L e x)) :=
    M.channel_perm e t x
  apply hg.eval
  intro g
  exact congrArg (· ^ 2) (rotate_corr e W f x g)

variable [DecidableEq L] [NeZero n] {B : ℝ}

def secondBound (n : ℕ) [NeZero n] (B : ℝ) : Eval (Labels n L) := fun Q =>
  advantage (uniform (Fin n)) (labelsAt n) f Q + B^2 * defect (uniform (Fin n)) (labelsAt n) Q

theorem list_second (hf : ∀ a, |f a| ≤ B) (l : List (Fin n)) (W : Labels n L → Score n)
    (hw : reads l.toFinset W) :
    M.exposedSq t f W ≤ condition (M.channel t) (expose (labelsAt n) l (secondBound f n B))
      (M.iid n) := by
  rw [exposedSq,Model.joint,expect_bind,
    ← disintegrate (M.iid n) (M.channel t) (fun y g => correlation f (W y) (y,g)^2)]
  apply expect_mono
  intro g
  let H := fun (w : Weight (Fin n)) (x : Labels n L) =>
    (signedScore (uniform (Fin n)) (labelsAt n) f w x)^2
  have hh (Q : FiniteLaw (Labels n L)) (w) : Q.expect (H w) ≤ secondBound f n B Q :=
    score_second _ _ _ _ hf w
  have hu := read_bound H hh l (M.post t g) (fun x => W x g)
    (fun x y he => congrFun (hw x y he) g)
  simp only [H,signedScore,labelsAt,expect_uniform,Fintype.card_fin,correlation,signedSum,sq_abs] at hu ⊢
  exact hu

theorem reveal_bound (hf : ∀ a, |f a| ≤ B) (hm : 0 < m) (hmn : m ≤ n)
    (S : Finset (Fin n)) (hS : 4*S.card ≤ m)
    (W : Labels n L → Score n) (hw : reads S W) :
    M.exposedSq t f W ≤ 2 * (M.pinned t f m n + B^2 * rootStep (Fintype.card L) m) := by
  let V := labelsAt (L := L) n
  let p := uniform (Fin n)
  have h₀ (Q : FiniteLaw (Labels n L)) : 0 ≤ secondBound f n B Q := by
    apply add_nonneg (advantage_nonneg _ _ _ _)
    exact mul_nonneg (sq_nonneg _) (expect_nonneg _ fun _ => expect_nonneg _ fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h (l : List (Fin n)) (hl : S.card ≤ l.toFinset.card) :
      M.exposedSq t f W ≤ condition (M.channel t) (expose V l (secondBound f n B)) (M.iid n) := by
    obtain ⟨e,he⟩ := move_subset S l.toFinset hl
    rw [← M.rotate_sq t f W e]
    exact M.list_second t f hf l _ (rotate_reads e hw he)
  have hr : 2*S.card ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine (cover_pins V hr hm hS (M.iid n) (M.channel t) h₀
    (expect_nonneg _ fun _ => sq_nonneg _) h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hn : 0 < n := by omega
  rw [pinned,dite_eq_left hn]
  conv_rhs => rhs; rw [← (M.law n t).expect_const (B^2 * rootStep (Fintype.card L) m)]
  rw [← expect_add]
  apply expect_mono
  intro g
  change randomPins p V m (secondBound f n B) (M.post t g) ≤ _
  unfold secondBound
  rw [pins_add,pins_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect_small p V (M.post t g) m) (sq_nonneg _))

end SBM
end Visibility

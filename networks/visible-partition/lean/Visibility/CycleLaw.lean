module
public import Visibility.CyclesCount
public import Visibility.JointVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

namespace Cycles
open Finset Function

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]

theorem independent_functions [Nonempty L] (p : I → FiniteLaw L)
    (s u : Finset I) (hd : Disjoint s u) {f g : (I → L) → ℝ}
    (hf : OnCoords f s) (hg : OnCoords g u) :
    (pi p).expect (fun x => f x * g x) = (pi p).expect f * (pi p).expect g := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let z := fun _ : I => Classical.arbitrary L
    rw [show f = fun _ => f z from funext fun x => hf x z (by simp)]
    simp
  | @insert i s hi ih =>
    have h := disjoint_insert_left.mp hd
    rw [← average_invariant p i,← average_invariant p i f,← ih h.2 (coords_avg p hf)]
    apply FiniteLaw.expect_congr
    intro x
    have he (a : L) : g (update x i a) = g x :=
      hg _ _ (fun j hj => update_of_ne (show j ≠ i from fun eq => h.1 (eq ▸ hj)) _ _)
    simp only [average,he,expect_mul_right]

variable {n k l : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def event (s : Finset (Edge n)) (g : Graph n) := ∏ e ∈ s, bit (g e)
def occurs (x : Loop k n) := event (edges x)
def count (k : ℕ) (g : Graph n) := ∑ x : Loop k n, occurs x g

theorem event_eq (s : Finset (Edge n)) (g : Graph n) :
    event s g = hit (fun h : Graph n => ∀ e ∈ s, h e = true) g := by
  by_cases h : ∀ e ∈ s, g e = true
  · rw [hit,ite_eq_left h]
    exact prod_eq_one fun e he => by simp [bit,h e he]
  · rw [hit,ite_eq_right h]
    push Not at h
    obtain ⟨e,he,hg⟩ := h
    exact prod_eq_zero he (by simp [bit,hg])

theorem event_mul (s r : Finset (Edge n)) (g : Graph n) :
    event s g * event r g = event (s ∪ r) g := by
  rw [event_eq,event_eq,event_eq]
  have he : (∀ e ∈ s ∪ r, g e = true) ↔
      (∀ e ∈ s, g e = true) ∧ (∀ e ∈ r, g e = true) := by
    simp [or_imp,forall_and]
  simp only [hit,he]
  split_ifs <;> norm_num1 <;> tauto

variable (M : SBM L) (t : ℝ)

def safe (n : ℕ) (b : ℝ) : Prop :=
  ∀ x : Labels n L, ∀ e, M.rate t x e ∈ Set.Icc (0:ℝ) 1 ∧ M.rate t x e ≤ b/n

theorem event_law {b : ℝ} (hs : safe M t n b) (s : Finset (Edge n)) :
    (M.law n t).expect (event s) =
      (M.iid n).expect (fun x => ∏ e ∈ s, M.rate t x e) := by
  rw [Model.law,output_expect]
  apply FiniteLaw.expect_congr
  intro x
  let f := fun (e : Edge n) (a : Bool) => if e ∈ s then bit a else 1
  have he (g : Graph n) : event s g = ∏ e, f e (g e) := by
    simp only [event,f,prod_ite_mem,univ_inter]
  rw [funext he,M.toModel.independent_edges _ _ f]
  have hc (e) : (coin (M.rate t x e)).expect (f e) = if e ∈ s then M.rate t x e else 1 := by
    rw [coin_mean (hs x e).1]
    by_cases h : e ∈ s <;> simp [f,h,bit]
  simp only [hc,prod_ite_mem,univ_inter]

theorem rate_arc (x : Loop k n) (i : Pos k) (w : Labels n L) :
    M.rate t w (arc x i) = t * M.kernel (w (x i)) (w (x (i+1)))/n := by
  unfold Model.rate arc
  rcases le_total (x i) (x (i+1)) with h|h
  · simp [min_eq_left h,max_eq_right h]
  · simp [min_eq_right h,max_eq_left h,M.symmetric (w (x (i+1))) (w (x i))]

theorem rate_prod (x : Loop k n) (w : Labels n L) :
    (∏ e ∈ edges x, M.rate t w e) =
    ∏ i, t * M.kernel (w (x i)) (w (x (i+1)))/n := by
  rw [edges,prod_image (arc_injective x).injOn]
  exact prod_congr rfl fun i _ => rate_arc _ _ x i _

theorem only_verts (x : Loop k n) :
    OnCoords (fun w : Labels n L => ∏ e ∈ edges x, M.rate t w e) (verts x) := by
  intro a b h
  dsimp only
  rw [rate_prod,rate_prod]
  exact prod_congr rfl fun i _ => by rw [h _ (vert_mem x i),h _ (vert_mem x (i+1))]

theorem separate {b : ℝ} (hs : safe M t n b) (x : Loop k n) (y : Loop l n)
    (hd : ¬ (common x y).Nonempty) :
    (M.law n t).expect (fun g => occurs x g * occurs y g) =
      (M.law n t).expect (occurs x) * (M.law n t).expect (occurs y) := by
  have : Nonempty L := M.inhabited
  have hv : Disjoint (verts x) (verts y) := by
    apply disjoint_left.mpr
    intro v hx hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hd ⟨j,(common_iff ..).mpr hx⟩
  have he : Disjoint (edges x) (edges y) := by
    apply disjoint_left.mpr
    intro e hx hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hd ⟨j,(common_iff ..).mpr (arc_ends hx).1⟩
  unfold occurs
  simp only [event_mul,event_law M t hs,prod_union he]
  exact independent_functions _ _ _ hv (only_verts M t x) (only_verts M t y)

end Cycles
end Visibility

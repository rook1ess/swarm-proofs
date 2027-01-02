module
public import Visibility.CoverTowers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d < b) (hr : 1 ≤ r)

include hb hr

theorem cover_raw (hg : Box d b g) (x : Fin (k+2) → L) :
    Covered hd b r (fun D => D (raw hd g x)) := by
  induction k generalizing g with
  | zero =>
    have he : x = word (x 0) (x 1) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [word,headLabel]
    rw [he]
    exact cover_pair hd hb hr hg (x 0) (x 1)
  | succ k ih =>
    obtain ⟨⟨j,y⟩,hx⟩ := (Fin.consEquiv (n := k+2) (fun _ => L)).surjective x
    rw [← hx]
    change Covered hd b r (fun D => D (raw hd g (headLabel j y)))
    exact cover_differential hd hb hr (fun w => raw hd w y) j (headLabel j y)
      (B := -((k:ℝ)+1)) (neg_ne_zero.mpr (by positivity)) (fun _ hw => ih hw y)
      (fun D _ c s hs => raw_eval_deriv D hd j c s hs y) hg

theorem cover_atom (hg : Box d b g) (x : Fin k → L) :
    Covered hd b r (fun D => D (atom hd g x)) := by
  cases k with
  | zero =>
    have he : atom hd g x = ∑ a, g a • position a := by
      ext u
      simp [atom,linearTest,position]
    simp only [he,map_sum,map_smul,smul_eq_mul]
    exact Covered.sum hb.le hr Finset.univ (fun a D => g a*D (position a))
      (fun a _ => Covered.scale hb.le hr (g a) (Covered.base hd hb.le hr a))
  | succ k =>
    rw [atom_raw hd hg]
    apply Covered.linear_apply hb.le hr
    cases k with
    | zero =>
      have he : raw hd g x = position (x 0) := by simp [raw]
      rw [he]
      exact Covered.base hd hb.le hr _
    | succ k => exact cover_raw hd hb hr hg x

theorem cover_sheet (hg : Box d b g) (k : ℕ) :
    Covered hd b r (fun D => sheet D hd g k) :=
  Covered.sum hb.le hr Finset.univ (fun x D => |D (atom hd g x)|)
    (fun _ _ => (cover_atom hd hb hr hg _).abs)

theorem cover_band (N m : ℕ) :
    Covered hd b r (fun D : Dual L => band D hd b r N m) := by
  unfold band
  apply Covered.sum hb.le hr
  intro j _
  exact Covered.sum hb.le hr Finset.univ
    (fun i D => sheet D hd (grid d b r i) j)
    (fun i _ => cover_sheet hd hb hr (grid_box hd hb.le hr i) j)

end ReplicaMetric
end Visibility

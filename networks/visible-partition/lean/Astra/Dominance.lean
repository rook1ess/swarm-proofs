module

public import Astra.FreeSecant

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Supply Chain

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {n : ℕ} [NeZero n]

namespace Supply
variable (A : Supply L) (n : ℕ) [NeZero n]

def noise (j : ℕ) :=
  A.push (show 0 ≤ j * unitRate n from mul_nonneg (Nat.cast_nonneg _) (unitRate_pos n).le) (full L)

theorem noise_mass (j : ℕ) : (A.noise n j).mass = A.mass+j*unitRate n := rfl

theorem noise_moment (j : ℕ) {f : Msg L → ℝ} (hf : Continuous f) :
    (A.noise n j).moment f =
      A.moment f + j*unitRate n*(∫ u, f u ∂(full L).val.toMeasure) :=
  A.push_int _ _ hf

theorem noise_succ_mass (j : ℕ) : (A.noise n (j+1)).mass = (A.noise n j).mass + unitRate n := by
  rw [noise_mass,noise_mass,Nat.cast_succ]; ring

theorem noise_succ_moment (j : ℕ) {f : Msg L → ℝ} (hf : Continuous f) :
    (A.noise n (j+1)).moment f =
      (A.noise n j).moment f + unitRate n*(∫ u, f u ∂(full L).val.toMeasure) := by
  rw [noise_moment _ _ _ hf,noise_moment _ _ _ hf,Nat.cast_succ]; ring

def addDir (D : Balanced L) := A.push (unitRate_pos n).le D

omit [DecidableEq L] in
theorem add_mass (D : Balanced L) : (A.addDir n D).mass = A.mass+unitRate n := rfl

omit [DecidableEq L] in
theorem add_moment (D : Balanced L) {f : Msg L → ℝ} (hf : Continuous f) :
    (A.addDir n D).moment f = A.moment f + unitRate n*(∫ u,f u ∂D.val.toMeasure) :=
  A.push_int _ _ hf

end Supply
namespace Sym
variable (S : Sym L) {A B : Supply L} {t u M : ℝ}

theorem star_congr (t : ℝ) (he : A.mass = B.mass)
    (hi : ∀ f : Msg L → ℝ, Continuous f → A.moment f = B.moment f) :
    S.star t A = S.star t B := congrArg Engine.select (S.field_eq _ _ he hi)

theorem star_mono (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hi : ∀ (x : Balanced L) (f : Msg L → ℝ), Supported f →
      A.moment f - A.mass*f (origin L) + t*((∫ z, f z ∂x.val.toMeasure) - f (origin L)) ≤
      B.moment f - B.mass*f (origin L) + u*((∫ z, f z ∂x.val.toMeasure) - f (origin L))) :
    Refines (S.star t A).val (S.star u B).val := by
  let R := max (1+t+A.mass) (1+u+B.mass)
  have ha : Fits R t A := ⟨(standard A ht).pos.trans_le (le_max_left _ _),ht,
    (standard A ht).cap.trans (le_max_left _ _)⟩
  have hb : Fits R u B := ⟨ha.pos,hu,(standard B hu).cap.trans (le_max_right _ _)⟩
  rw [S.star_eq ha,S.star_eq hb]
  apply Engine.select_mono
  intro x
  apply S.bp_mono ha.pos.le (input ha x).property (input hb x).property
  intro f hf
  apply le_of_mul_le_mul_left _ ha.pos
  rw [input_int _ x hf.1,input_int _ x hf.1]
  linarith [hi x f hf]

theorem dominate_time (ht : 0 ≤ t) (hu : 0 ≤ u) (hut : u ≤ t+unitRate n)
    (A : Supply L) (j : ℕ) :
    Refines (S.star u (A.noise n j)).val (S.star t (A.noise n (j+1))).val := by
  apply S.star_mono hu ht
  intro x f hf
  rw [noise_succ_mass,noise_succ_moment _ _ _ hf.1]
  have hl := origin_le x.property f hf
  change (∫ z, f z ∂Measure.dirac (origin L)) ≤ _ at hl
  rw [integral_dirac] at hl
  have hh : (∫ z, f z ∂x.val.toMeasure) ≤ (∫ z, f z ∂(full L).val.toMeasure) :=
    refines_reveal x.property f hf
  linarith [mul_le_mul_of_nonneg_right hut (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left hh (unitRate_pos n).le]

theorem dominate_dir (ht : 0 ≤ t) (A : Supply L) (j : ℕ) (D : Balanced L) :
    Refines (S.star t ((A.noise n j).addDir n D)).val
      (S.star t (A.noise n (j+1))).val := by
  apply S.star_mono ht ht
  intro x f hf
  rw [noise_succ_mass,noise_succ_moment _ _ _ hf.1,add_mass,add_moment _ _ _ hf.1]
  have hh : (∫ z, f z ∂D.val.toMeasure) ≤ (∫ z, f z ∂(full L).val.toMeasure) :=
    refines_reveal D.property f hf
  linarith [mul_le_mul_of_nonneg_left hh (unitRate_pos n).le]

theorem noise_mono (ht : 0 ≤ t) (A : Supply L) {j k : ℕ} (h : j ≤ k) :
    Refines (S.star t (A.noise n j)).val (S.star t (A.noise n k)).val := by
  induction k,h using Nat.le_induction with
  | base => exact Refines.refl _
  | succ k _ ih => exact ih.trans (S.dominate_time ht ht
      (le_add_of_nonneg_right (unitRate_pos n).le) A k)

end Sym
end Astra

module
public import Swarm.Main

@[expose] public section
namespace Fit.Rational
open Finset

abbrev Data (ι : Type) := ι × ι → ℚ
abbrev Plan (ι : Type) := ι × ι → ℚ → ℚ
variable {ι : Type}

noncomputable def reals (u : Data ι) : Mat ι := fun e => u e
noncomputable def liftSet (S : Finset ℚ) := S.image (fun h : ℚ => (h : ℝ))
noncomputable def liftP (p : Plan ι) : Law ι := by
  classical
  exact fun e h => if hh : ∃ r : ℚ, (r : ℝ) = h then p e hh.choose else 0

@[simp] theorem liftP_eq (p : Plan ι) (e) (r : ℚ) : liftP p e r = (p e r : ℝ) := by
  have h : ∃ q : ℚ, (q : ℝ) = r := ⟨r,rfl⟩
  rw [liftP,dite_eq_left h, Rat.cast_injective h.choose_spec]

@[simp] theorem mem_lift (S : Finset ℚ) (r : ℚ) : (r:ℝ) ∈ liftSet S ↔ r ∈ S := by
  simp [liftSet]

theorem lift_insert (S : Finset ℚ) (r : ℚ) :
    liftSet (insert r S) = insert (r:ℝ) (liftSet S) := by simp [liftSet]

theorem lift_min (S : Finset ℚ) (h : S.Nonempty) (k : (liftSet S).Nonempty) :
    (liftSet S).min' k = ((S.min' h : ℚ) : ℝ) := by
  exact min'_image (fun a b h => Rat.cast_le.mpr h) S k

theorem lift_gap (B : Finset ℚ) (l r : ℚ) :
    ((l:ℝ),(r:ℝ)) ∈ gaps (liftSet B) ↔ (l,r) ∈ gaps B := by
  rw [gap_mem,gap_mem,mem_lift,mem_lift,Rat.cast_lt]
  simp only [liftSet,forall_mem_image,Rat.cast_le]

theorem mesh_iff {K : Type} [LinearOrder K] [Field K] (B : Finset K) (x : K) :
    x ∈ mesh B ↔ x ∈ B ∨ ∃ l r, (l,r) ∈ gaps B ∧
      ∃ k ∈ Icc 1 19, tick l r k = x := by
  simp [mesh]

theorem lift_mesh (B : Finset ℚ) : mesh (liftSet B) = liftSet (mesh B) := by
  have ht (l r : ℚ) (k) : tick (l:ℝ) (r:ℝ) k = (tick l r k : ℚ) := by simp [tick]
  ext x
  rw [mesh_iff]
  constructor
  · rintro (h | ⟨l,r,hg,k,hk,rfl⟩)
    · exact image_mono (fun h : ℚ => (h:ℝ)) (mesh_sub B) h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp (gap_mem.mp hg).1
      obtain ⟨b,_,rfl⟩ := mem_image.mp (gap_mem.mp hg).2.1
      rw [ht,mem_lift,mesh_iff]
      exact .inr ⟨a,b,(lift_gap B _ _).mp hg,k,hk,rfl⟩
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rcases (mesh_iff _ _).mp hq with hq | ⟨l,r,hg,k,hk,rfl⟩
    · exact .inl ((mem_lift _ _).mpr hq)
    · exact .inr ⟨_,_,(lift_gap B _ _).mpr hg,k,hk,ht _ _ _⟩

section
variable [Fintype ι] [LinearOrder ι]

theorem lift_base (D : Data ι) : base (reals D) = liftSet (base D) := by
  unfold base
  split <;> simp [liftSet,image_image,reals,Function.comp_def]

theorem lift_grid (D : Data ι) : grid (reals D) = liftSet (grid D) := by
  rw [grid,lift_base,lift_mesh]; rfl

theorem lift_floor (D : Data ι) : floorH (reals D) = ((floorH D : ℚ) : ℝ) := by
  unfold floorH
  simp only [lift_base]
  exact lift_min ..

theorem lift_pad (D : Data ι) (e) : padded (reals D) e = ((padded D e : ℚ) : ℝ) := by
  unfold padded
  split_ifs <;> first | rfl | exact lift_floor D
end

def sep (L : Finset ℚ) (p : Plan ι) (s : ℚ) : Data ι :=
  fun e => ∑ h ∈ L, if s < h then p e h else 0

theorem lift_tail (L : Finset ℚ) (p : Plan ι) (s : ℚ) :
    tail (liftSet L) (liftP p) s = reals (sep L p s) := by
  funext e
  unfold tail liftSet reals sep
  rw [sum_image Rat.cast_injective.injOn,Rat.cast_sum]
  exact sum_congr rfl fun h _ => by simp [apply_ite Rat.cast]

def rectQ (a b : List ι) (x : Data ι) :=
  (a.map fun i => (b.map fun j => x (i,j)).sum).sum

def capQ (a b : List ι) : ℚ := 1/12 * a.length * b.length

theorem lift_rect (a b : List ι) (x : Data ι) :
    rect a b (reals x) = (rectQ a b x : ℝ) := by
  simp [rect,rectQ,reals,Rat.cast_list_sum,Function.comp_def]

theorem lift_cap (a b : List ι) : cap a b = (capQ a b : ℝ) := by
  simp [cap,TreeTail.delta,capQ]

#print axioms lift_grid
#print axioms lift_tail
end Fit.Rational
end

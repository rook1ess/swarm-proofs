module
public import Swarm.Cramer

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {α : Type} {d n m : ℕ} {r t : Row α}

structure BoundedRow (d n : ℕ) (r : Row α) : Prop where
  b : Fits d n r.b
  c : ∀ i, Fits d n (r.c i)

theorem BoundedRow.weaken (h : BoundedRow d n r) (e : n ≤ m) : BoundedRow d m r :=
  ⟨h.b.weaken e,fun i => (h.c i).weaken e⟩

theorem BoundedRow.plus (h : BoundedRow d n r) (g : BoundedRow d m t) :
    BoundedRow d (n+m) (plus r t) :=
  ⟨h.b.add g.b,fun i => (h.c i).add (g.c i)⟩

theorem BoundedRow.minus (h : BoundedRow d n r) (g : BoundedRow d m t) :
    BoundedRow d (n+m) (minus r t) :=
  ⟨h.b.sub g.b,fun i => (h.c i).sub (g.c i)⟩

theorem eqRows_bound (h : BoundedRow d n r) (g : BoundedRow d m t) :
    ∀ u ∈ eqRows r t, BoundedRow d (n+m) u := by
  intro u hu
  simp [eqRows] at hu
  rcases hu with rfl | rfl
  · exact h.minus g
  · rw [add_comm]; exact g.minus h

theorem total_bound {β : Type} (B : Finset β) (f : β → Row α)
    (h : ∀ i ∈ B, BoundedRow d n (f i)) : BoundedRow d (B.card*n) (total B f) :=
  ⟨fits_sum B _ fun i hi => (h i hi).b,fun j => fits_sum B _ fun i hi => (h i hi).c j⟩

theorem num_bound {q : ℚ} (h : Fits d n q) : BoundedRow d n (num (α := α) q) :=
  ⟨h,fun _ => Fits.zero ..⟩

theorem scaled_coord [DecidableEq α] (i : α) {q : ℚ} (h : Fits d n q) :
    BoundedRow d n (scale q (coord i)) := by
  constructor
  · simp only [scale,coord,mul_zero]; exact Fits.zero ..
  · intro j
    simp only [scale,coord]
    split
    · simpa using h
    · rw [mul_zero]; exact Fits.zero ..

theorem coord_bound [DecidableEq α] (i : α) (h : d ≤ n) : BoundedRow d n (coord i) := by
  refine ⟨Fits.zero ..,fun j => ?_⟩
  simp only [coord]
  split
  · exact (Fits.one _).weaken h
  · exact Fits.zero ..

variable {ι : Type} [LinearOrder ι]

theorem sep_bound (L : Finset ℚ) (s : ℚ) (e : ι × ι) :
    BoundedRow d (L.card*d) (sepRow L s e) := by
  apply total_bound
  intro i _
  split
  · exact coord_bound _ le_rfl
  · exact num_bound (Fits.zero ..)

theorem edge_bound (L : Finset ℚ) (e : ι × ι) (r) (hr : r ∈ edgeRows L e) :
    BoundedRow d ((L.card+2)*d) r := by
  rcases List.mem_append.mp hr with hr | hr
  · have a : BoundedRow d (L.card*d) (normRow L e) :=
      total_bound _ _ (fun _ _ => coord_bound _ le_rfl)
    apply (eqRows_bound a (num_bound (Fits.one _)) _ hr).weaken
    rw [add_mul]; omega
  · obtain ⟨h,_,hh⟩ := List.mem_flatMap.mp hr
    apply (eqRows_bound (coord_bound _ (le_refl d)) (coord_bound _ le_rfl) r hh).weaken
    rw [add_mul]; omega

variable [Fintype ι]

theorem layer_bound (L : Finset ℚ) (s) (r) (hr : r ∈ layerRows ι L s) :
    BoundedRow d (3*L.card*d) r := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    apply (eqRows_bound (sep_bound (d := d) _ _ _) (num_bound (Fits.zero d 0)) r hi).weaken
    rw [mul_assoc]; omega
  · obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hr
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
    rw [List.mem_singleton.mp hk]
    apply (((sep_bound (d := d) _ _ _).plus (sep_bound _ _ _)).minus (sep_bound _ _ _)).weaken
    rw [mul_assoc]; omega

def scaleD (D : Data ι) := (20*W D)^2
def maxD (D : Data ι) := (40*M D)^2
def factor (D : Data ι) := (Fintype.card ι)^2 * (grid D).card + 3*(grid D).card + 3
def widthD (D : Data ι) := factor D + (4 * inputBits D + 11)

theorem obj_bound (D : Data ι) :
    BoundedRow (scaleD D) (Fintype.card ι ^ 2 * ((grid D).card * maxD D))
      (objRow (padded D) (grid D)) := by
  have h : Fintype.card ι ^ 2 = (univ : Finset (ι × ι)).card := by simp [sq]
  rw [h]
  exact total_bound _ _ fun e _ => total_bound _ _ fun i hi =>
    scaled_coord _ (obj_fit D e i hi)

theorem scale_info (D : Data ι) : 0 < scaleD D ∧ scaleD D ≤ maxD D ∧
    factor D * maxD D < 2 ^ widthD D := by
  have := W_pos D
  refine ⟨by unfold scaleD; positivity,
    Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (W_le D)) 2,?_⟩
  rw [widthD,pow_add]
  have h : maxD D < 2 ^ (4 * inputBits D + 11) := by
    unfold maxD M
    rw [mul_pow,← pow_mul,show 2*inputBits D*2 = 4*inputBits D by ring,pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 40^2 < 2^11) (by positivity)
  exact (Nat.mul_le_mul_right _ (show factor D < 2^factor D from Nat.lt_two_pow_self).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left h (by positivity))

theorem all_rows_bound (D : Data ι) (r) (hr : r ∈ rows (padded D) (grid D)) :
    BoundedRow (scaleD D) (2^widthD D) r := by
  obtain ⟨_,hs,hu⟩ := scale_info D
  apply BoundedRow.weaken _ hu.le
  unfold factor
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hr
      exact (edge_bound _ _ _ he).weaken (Nat.mul_le_mul (by omega) hs)
    · obtain ⟨s,_,he⟩ := List.mem_flatMap.mp hr
      exact (layer_bound _ _ _ he).weaken (Nat.mul_le_mul (by omega) hs)
  · rw [List.mem_singleton.mp hr]
    apply ((coord_bound _ hs).minus (obj_bound D)).weaken
    rw [← mul_assoc,add_mul,add_mul]
    omega

#print axioms all_rows_bound
end Fit.Rational
end

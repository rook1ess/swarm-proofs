module
public import Swarm.Rows

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {L : Finset ℚ} {p : Law ι} {x : Var ι → ℝ}

def Links (L : Finset ℚ) (x : Var ι → ℝ) (p : Law ι) :=
  ∀ e, ∀ h ∈ L, x (some (e,h)) = p e h

theorem mass_val (a : Links L x p) (e) (h) (hh : h ∈ L) :
    valR (vars ι L) x (massRow e h) = p e h :=
  (val_coord _ _ ((mem_vars ..).mpr hh)).trans (a _ _ hh)

theorem norm_val (a : Links L x p) (e) :
    valR (vars ι L) x (normRow L e) = ∑ h ∈ liftSet L, p e h := by
  rw [normRow,val_total,liftSet,sum_image Rat.cast_injective.injOn]
  exact sum_congr rfl (mass_val a e)

theorem sep_val (a : Links L x p) (s : ℚ) (e) :
    valR (vars ι L) x (sepRow L s e) = tail (liftSet L) p s e := by
  rw [sepRow,val_total,tail,liftSet,sum_image Rat.cast_injective.injOn]
  refine sum_congr rfl fun h hh => ?_
  simp only [Rat.cast_lt]
  split
  · exact mass_val a e _ hh
  · simp

theorem obj_val (a : Links L x p) (D : Data ι) :
    valR (vars ι L) x (objRow D L) = cost (liftSet L) (reals D) p := by
  rw [objRow,val_total,cost]
  refine sum_congr rfl fun e _ => ?_
  rw [val_total,liftSet,sum_image Rat.cast_injective.injOn]
  exact sum_congr rfl fun h hh => by
    rw [val_scale,mass_val a e h hh,Rat.cast_pow,Rat.cast_sub,mul_comm]; rfl

theorem edge_spec (a : Links L x p) (e) :
    Holds (vars ι L) x (edgeRows L e) ↔
    (∑ h ∈ liftSet L, p e h) = 1 ∧ ∀ h ∈ liftSet L, p e h = p e.swap h := by
  simp only [edgeRows,holds_append,holds_eq,norm_val a,val_num,Rat.cast_one,holds_all,mem_sort]
  apply and_congr_right
  intro _
  unfold liftSet
  rw [forall_mem_image]
  exact forall_congr' fun h => forall_congr' fun hh => by rw [mass_val a _ _ hh,mass_val a _ _ hh]

theorem layer_spec (a : Links L x p) (s) :
    Holds (vars ι L) x (layerRows ι L s) ↔
      (∀ i, tail (liftSet L) p s (i,i) = 0) ∧
      ∀ i j k, tail (liftSet L) p s (i,j) ≤
        tail (liftSet L) p s (i,k) + tail (liftSet L) p s (k,j) := by
  simp only [layerRows,holds_append,holds_all,holds_eq,holds_one,mem_points,mem_pairs,
    true_implies,val_num,Rat.cast_zero,val_minus,val_plus,sep_val a,sub_nonneg,Prod.forall]

theorem encoding (D : Data ι) (a : Links L x p) :
    Valid (vars ι L) (rows D L) x ↔
    Feasible (liftSet L) p ∧ cost (liftSet L) (reals D) p ≤ x none := by
  change ((∀ i ∈ vars ι L, 0 ≤ x i) ∧ Holds (vars ι L) x (rows D L)) ↔ _
  simp only [rows,holds_append,holds_all,mem_pairs,true_implies,mem_sort,edge_spec a,
    layer_spec a,holds_one,val_minus,val_coord _ _ (goal_var L),obj_val a,sub_nonneg]
  constructor
  · rintro ⟨hn,⟨he,ht⟩,ho⟩
    have nn : ∀ e, ∀ h ∈ liftSet L, 0 ≤ p e h := by
      intro e r hr
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hr
      rw [← a _ _ hh]
      exact hn _ ((mem_vars ..).mpr hh)
    refine ⟨⟨nn,fun e => (he e).1,fun i j => (he (i,j)).2,?_⟩,ho⟩
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    refine ⟨?_,(ht _ hs).1,?_,(ht _ hs).2⟩
    · intro e
      unfold tail
      constructor
      · exact sum_nonneg fun h hh => by split; exact nn e h hh; exact le_rfl
      · rw [← (he e).1]
        exact sum_le_sum fun h hh => by split; exact le_rfl; exact nn e h hh
    · intro i j
      exact sum_congr rfl fun h hh => by rw [(he (i,j)).2 _ hh]; rfl
  · rintro ⟨hp,hc⟩
    refine ⟨?_,⟨?_,?_⟩,hc⟩
    · rintro (_ | ⟨e,h⟩) hi
      · exact le_trans (sum_nonneg fun e _ => sum_nonneg fun h hh =>
          mul_nonneg (hp.nn e _ hh) (sq_nonneg _)) hc
      · have hh := (mem_vars ..).mp hi
        rw [a _ _ hh]
        exact hp.nn e _ ((mem_lift ..).mpr hh)
    · rintro ⟨i,j⟩; exact ⟨hp.prob _,hp.sym i j⟩
    · intro s hs
      have h := hp.semi _ ((mem_lift L s).mpr hs)
      exact ⟨h.diag,h.tri⟩

#print axioms encoding
end Fit.Rational
end

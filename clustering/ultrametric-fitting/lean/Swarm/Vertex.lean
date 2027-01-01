module
public import Swarm.Solver

@[expose] public section
namespace Fit.FM
open Finset
variable {α : Type} {S : Finset α} {R : List (Row α)} {x y : α → ℝ}

structure Active (S : Finset α) (R : List (Row α)) (x y : α → ℝ) : Prop where
  zeros : ∀ i ∈ S, x i = 0 → y i = 0
  rows : ∀ r ∈ R, valR S x r = 0 → valR S y r = 0

def Vertex (S : Finset α) (R : List (Row α)) (x : α → ℝ) :=
  ∀ y, Active S R x y → ∀ i ∈ S, x i = y i

theorem val_congr (h : ∀ i ∈ S, x i = y i) (r : Row α) : valR S x r = valR S y r := by
  unfold valR
  exact congrArg _ (sum_congr rfl fun i hi => by rw [h i hi])

theorem vertex_congr (h : ∀ i ∈ S, x i = y i) (v : Vertex S R x) : Vertex S R y := by
  intro w hw i hi
  have ha : Active S R x w := by
    constructor
    · intro j hj; rw [h _ hj]; exact hw.zeros _ hj
    · intro r hr; rw [val_congr h]; exact hw.rows _ hr
  exact (h _ hi).symm.trans (v w ha _ hi)

theorem valid_congr (h : ∀ i ∈ S, x i = y i) (v : Valid S R x) : Valid S R y := by
  exact ⟨fun i hi => (v.1 i hi).trans_eq (h i hi),
    fun r hr => (v.2 r hr).trans_eq (val_congr h r)⟩

variable [DecidableEq α] {j : α}

theorem active_proj (hj : j ∉ S) (hv : Valid (insert j S) R x)
    (h : Active (insert j S) R x y) : Active S (project j R) x y := by
  refine ⟨fun i hi => h.zeros i (mem_insert_of_mem hi),?_⟩
  intro r hr he
  rcases mem_project.mp hr with ⟨hu,hc⟩ | ⟨l,hl,hcl,u,hu,hcu,rfl⟩
  · have a := hv.2 r hu
    have b := mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hc : (r.c j:ℝ) ≤ 0)
      (hv.1 j (mem_insert_self ..))
    have u := h.rows r hu (le_antisymm (by rw [val_insert hj,he,zero_add]; exact b) a)
    rw [val_insert hj] at a u
    have hz : (r.c j:ℝ) * x j = 0 := by linarith
    rcases mul_eq_zero.mp hz with e | e
    · rwa [e,zero_mul,add_zero] at u
    · rwa [h.zeros j (mem_insert_self ..) e,mul_zero,add_zero] at u
  · have iden (w : α → ℝ) : valR S w (mix j l u) =
        (l.c j:ℝ) * valR (insert j S) w u - (u.c j:ℝ) * valR (insert j S) w l := by
      rw [mix_val,val_insert hj,val_insert hj]; ring
    rw [iden] at he ⊢
    have a : (0 : ℝ) < l.c j := Rat.cast_pos.mpr hcl
    have b : (u.c j : ℝ) < 0 := Rat.cast_lt_zero.mpr hcu
    have hn := mul_nonneg a.le (hv.2 u hu)
    have hm := mul_nonpos_of_nonpos_of_nonneg b.le (hv.2 l hl)
    have hz : valR (insert j S) x u = 0 :=
      (mul_eq_zero.mp (show (l.c j:ℝ) * valR (insert j S) x u = 0 by linarith)).resolve_left a.ne'
    have hz' : valR (insert j S) x l = 0 :=
      (mul_eq_zero.mp (show (u.c j:ℝ) * valR (insert j S) x l = 0 by linarith)).resolve_left b.ne
    rw [h.rows _ hu hz,h.rows _ hl hz',mul_zero,mul_zero,sub_zero]

theorem extend_eq (hj : j ∉ S) (z : α → ℚ) (R : List (Row α)) (i) (hi : i ∈ S) :
    realX (extend j S R z) i = realX z i := by
  simp [realX,extend,Function.update_of_ne (show i ≠ j by grind)]

theorem vertex_extend (hj : j ∉ S) {z : α → ℚ}
    (hv : Valid (insert j S) R (realX (extend j S R z)))
    (v : Vertex S (project j R) (realX z)) :
    Vertex (insert j S) R (realX (extend j S R z)) := by
  intro y hy i hi
  have eq := (vertex_congr (fun i hi => (extend_eq hj z R i hi).symm) v) y
    (active_proj hj hv hy)
  rcases mem_insert.mp hi with e | hi
  · subst i
    have he : realX (extend j S R z) j = (lower j S R z:ℝ) := by simp [realX,extend]
    rcases (lower_spec j S R z).2.2 with h | ⟨r,hr,hc,h⟩
    · rw [he,h]; exact (hy.zeros _ (mem_insert_self ..) (he.trans h)).symm
    · have u : valR (insert j S) (realX (extend j S R z)) r = 0 := by
        rw [val_insert hj,val_congr (extend_eq hj z R),he]; exact h
      have w := hy.rows r hr u
      rw [val_insert hj,val_congr eq] at u
      rw [val_insert hj] at w
      exact mul_left_cancel₀ hc.ne' (add_left_cancel (u.trans w.symm))
  · exact eq i hi

/-- The reference solver returns a point uniquely determined by its tight rows. -/
theorem solve_vertex {t : α} (ks : List α) (R : List (Row α)) (ht : t ∉ ks)
    (hd : ks.Nodup) (hv : Valid (support t ks) R (realX (solve t ks R))) :
    Vertex (support t ks) R (realX (solve t ks R)) := by
  induction ks generalizing R with
  | nil =>
    simp only [support,List.toFinset_nil,solve] at hv ⊢
    exact vertex_extend (notMem_empty _) hv (by simp [Vertex])
  | cons j ks ih =>
    simp only [List.mem_cons,not_or] at ht
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    have hne : j ∉ support t ks := by simp [support,hj,Ne.symm ht.1]
    have hs : support t (j :: ks) = insert j (support t ks) := by
      simp only [support,List.toFinset_cons,insert_comm t j]
    rw [hs,solve] at hv ⊢
    exact vertex_extend hne hv (ih _ ht.2 hd
      (valid_congr (extend_eq hne _ _) (project_valid hne hv)))

#print axioms solve_vertex
end Fit.FM
end

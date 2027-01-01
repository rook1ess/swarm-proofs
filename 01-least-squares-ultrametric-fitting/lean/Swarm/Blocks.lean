module
public import Swarm.Levels

@[expose] public section
noncomputable section
namespace Fit
open TreeTail Finset
variable {ι : Type} {a b : List ι} {x z : Mat ι}

theorem rect_right (a b c : List ι) (x : Mat ι) :
    rect a (b ++ c) x = rect a b x + rect a c x := by
  simp only [rect,List.map_append,List.sum_append,List.sum_map_add]

theorem rect_left (a b c : List ι) (x : Mat ι) :
    rect (a ++ b) c x = rect a c x + rect b c x := by
  simp [rect]

theorem Semi.swap (hx : Semi x) (a b : List ι) : rect a b x = rect b a x := by
  induction a with
  | nil => simp [rect]
  | cons i a ih =>
    rw [← List.singleton_append,rect_left,rect_right,ih]
    simp [rect, hx.sym i]

theorem History.self (h : History x a) (hx : Semi x) : rect a a x ≤ cap a a := by
  induction h with
  | leaf i => norm_num [rect,cap,delta,hx.diag]
  | @join a b _ _ hab ih jh =>
    rw [rect_left,rect_right,rect_right,hx.swap b a]
    simp only [cap,List.length_append,Nat.cast_add] at *
    linarith only [ih,jh,hab]

theorem Semi.lip (hx : Semi x) (i j k : ι) : |x (i,k) - x (j,k)| ≤ x (i,j) := by
  have h := hx.tri j k i
  rw [hx.sym j i] at h
  exact abs_le.mpr ⟨by linarith, by linarith [hx.tri i k j]⟩

theorem cross_le (a b : List ι) (f : ι → ℝ) (h : ∀ i j, |f i - f j| ≤ x (i,j)) :
    cross (a.map f) (b.map f) ≤ rect a b x := by
  simp only [cross,pair,total,List.map_map,Function.comp_def]
  exact map_sum_le a fun i _ => map_sum_le b fun j _ => h i j

theorem History.tree (h : History x a) (f : ι → ℝ) (hf : ∀ i j, |f i - f j| ≤ x (i,j)) :
    Tree delta (a.map f) := by
  induction h with
  | leaf i => exact .leaf (f i)
  | join _ _ hab ih jh =>
    rw [List.map_append]
    refine .join ih jh ?_
    simpa only [N, List.length_map, cap] using (cross_le _ _ f hf).trans hab

def rows (a : List ι) (z : Mat ι) := a.map fun i j => z (i,j)

theorem History.common (h : History x a) (b : List ι)
    (hz : ∀ i j k, |z (i,k) - z (j,k)| ≤ x (i,j)) : CommonTree b (rows a z) := by
  induction h with
  | leaf i => exact .leaf (fun j => z (i,j))
  | @join a c _ _ hac ih jh =>
    unfold rows
    rw [List.map_append]
    refine .join ih jh fun k _ => ?_
    simp only [col,List.map_map,Function.comp_def,List.length_map]
    exact (cross_le a c (fun i => z (i,k)) (fun i j => hz i j k)).trans hac

def avg (a b : List ι) (z : Mat ι) := ev a fun i => ev b fun j => z (i,j)

theorem avg_mul (a b : List ι) (ha : a ≠ []) (hb : b ≠ []) (z : Mat ι) :
    avg a b z * a.length * b.length = rect a b z := by
  have h1 : (a.length : ℝ) ≠ 0 := by simpa using ha
  have h2 : (b.length : ℝ) ≠ 0 := by simpa using hb
  unfold avg ev rect
  rw [div_mul_cancel₀ _ h1,← List.sum_map_mul_right]
  simp only [div_mul_cancel₀ _ h2]

theorem avg_cap (ha : a ≠ []) (hb : b ≠ []) :
    avg a b x ≤ delta ↔ rect a b x ≤ cap a b := by
  have h1 : (0 : ℝ) < a.length := by simpa using List.length_pos_iff.mpr ha
  have h2 : (0 : ℝ) < b.length := by simpa using List.length_pos_iff.mpr hb
  rw [← avg_mul a b ha hb,cap,mul_le_mul_iff_left₀ h2,mul_le_mul_iff_left₀ h1]

/-- This signed mass is 10 times the selected third minus 3 times the total. -/
def bias (v : ℝ) := 10 * max (v - 2/3) 0 - 3 * v

theorem block_bound (ha : History x a) (hb : History x b)
    (unit : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (sym : ∀ i j, z (i,j) = z (j,i))
    (lip : ∀ i j k, |z (i,k)-z (j,k)| ≤ x (i,j))
    (hm : avg a b z ≤ 11/12) : rect a b (fun e => bias (z e)) ≤ 0 := by
  have mu_eq : mu (matrix b (rows a z)) = avg a b z := by
    simp only [mu_ev, matrix, rows, ev_map, mean_map, avg]
  have h := rectangle_tail (ha.common b lip) hb.ne (by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact hb.tree _ fun j k => by
      rw [sym i j,sym i k]; exact lip j k i)
    (by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      exact fun j _ => unit (i,j)) (by rwa [mu_eq])
  rw [mu_eq] at h
  simp only [J,matrix,rows,ev_map,F,excess,avg] at h
  rw [← avg_mul a b ha.ne hb.ne]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  simp only [avg,bias,ev_sub,ev_mul]
  linarith only [h]

theorem within (ha : History x a) (hx : Semi x) :
    rect a a (fun e => bias (x e)) ≤ 0 := by
  apply block_bound ha ha hx.unit hx.sym hx.lip
  exact ((avg_cap ha.ne ha.ne).mpr (ha.self hx)).trans (by norm_num [delta])

theorem apart (ha : History x a) (hb : History x b) (hx : Semi x)
    (hn : ¬ rect a b x ≤ cap a b) : rect a b (fun e => bias (1 - x e)) ≤ 0 := by
  apply block_bound (z := fun e => 1 - x e) ha hb
  · intro e; constructor <;> linarith [(hx.unit e).1,(hx.unit e).2]
  · intro i j; rw [hx.sym i j]
  · intro i j k
    rw [show 1-x (i,k)-(1-x (j,k)) = -(x (i,k)-x (j,k)) by ring,abs_neg]
    exact hx.lip i j k
  · have hu := mt (avg_cap ha.ne hb.ne).mp hn
    simp only [avg,ev_sub,ev_const b hb.ne,ev_const a ha.ne]
    unfold avg delta at hu
    linarith

#print axioms History.common
#print axioms within
#print axioms apart
end Fit
end
end

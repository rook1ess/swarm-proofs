module
public import Swarm.Minimum

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} {L B : Finset ℝ} {V : Mat ι}

def atom (V : Mat ι) : Law ι := fun e h => if h = V e then 1 else 0

theorem tail_atom (hm : ∀ e, V e ∈ L) (s : ℝ) (e) :
    tail L (atom V) s e = if s < V e then 1 else 0 := by
  unfold tail atom
  rw [sum_eq_single_of_mem _ (hm e)]
  · simp
  · intro h _ hn; simp [hn]

theorem atom_feasible (h : Strong V) (hm : ∀ e, V e ∈ L)
    (hd : ∀ i, ∀ s ∈ L, V (i,i) ≤ s) : Feasible L (atom V) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e r _; unfold atom; split <;> norm_num
  · intro e; simp [atom,hm]
  · intro i j r _; simp only [atom,h.sym i j]
  · intro s hs
    constructor
    · intro e; rw [tail_atom hm]; split <;> norm_num
    · intro i; rw [tail_atom hm,ite_eq_right (hd i _ hs).not_gt]
    · intro i j; rw [tail_atom hm,tail_atom hm,h.sym i j]
    · intro i j k
      simp only [tail_atom hm]
      have he := le_max_iff.mp (h.tri i j k)
      split_ifs <;> grind

variable [Fintype ι]

theorem atom_cost (D : Mat ι) (hm : ∀ e, V e ∈ L) :
    cost L D (atom V) = loss D V := by
  unfold cost loss atom
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem _ (hm e)]
  · simp
  · intro h _ hn; simp [hn]

theorem grid_loss (D : Mat ι) (hB : B.Nonempty) (hn : ∀ x ∈ B, 0 ≤ x)
    (hd : ∀ e, max 0 (D e) ∈ B)
    (h : V ∈ box ι (B.min' hB) (B.max' hB))
    (ho : ∀ W ∈ box ι (B.min' hB) (B.max' hB), loss D V ≤ loss D W)
    (q : ℝ → ℝ) (hfix : ∀ v ∈ B, q v = v)
    (hq : ∀ v, ∀ x ∈ mesh B, |q v - v| ≤ |x - v|) :
    39 * loss D (q ∘ V) ≤ 40 * loss D V := by
  have step (v) (hv : v ∈ univ.image V) :
      39 * (∑ e with V e = v, (D e - q v)^2) ≤ 40 * (∑ e with V e = v, (D e - v)^2) := by
    by_cases hm : v ∈ B
    · rw [hfix v hm]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨e,_,he⟩ := mem_image.mp hv
    have ha : B.min' hB < v := lt_of_le_of_ne (he ▸ h.1.1 e)
      (fun eq => hm (eq ▸ B.min'_mem hB))
    have hb : v < B.max' hB := lt_of_le_of_ne (he ▸ h.1.2 e)
      (fun eq => hm (eq.symm ▸ B.max'_mem hB))
    obtain ⟨l,r,hg,hl,hr⟩ := has_gap hB hm ha.le hb.le
    obtain ⟨hl',hr',hlr,hgap⟩ := gap_mem.mp hg
    obtain ⟨u,hu,hu'⟩ := near_tick hg hl hr
    refine RoundingChecks.grid_bucket _ D l v r (q v) (bucket_mean D h ho ha hb) ?_ ?_ ?_ ?_
    · intro i _
      rcases hgap _ (hd i) with hx | hx
      · have hxl := (le_max_right _ _).trans hx
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxl) (sub_nonpos.mpr (hxl.trans hlr.le))
      · have hxr := (le_max_iff.mp hx).resolve_left ((hn _ hl').trans_lt hlr).not_ge
        exact mul_nonneg (sub_nonneg.mpr (hlr.le.trans hxr)) (sub_nonneg.mpr hxr)
    · simpa [abs_of_neg (sub_neg.mpr hl),neg_sub] using hq v _ (mesh_sub B hl')
    · simpa [abs_of_pos (sub_pos.mpr hr)] using hq v _ (mesh_sub B hr')
    · linarith only [hu',hq v u hu]
  have sums (g : ℝ → ℝ) :
      (∑ v ∈ univ.image V, ∑ e with V e = v, (D e - g v)^2) = loss D (g ∘ V) := by
    unfold loss
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image V) (g := V)
      (fun e he => mem_image_of_mem V he)]
    refine sum_congr rfl fun v _ => sum_congr rfl fun e he => ?_
    rw [Function.comp_apply,(mem_filter.mp he).2,sub_sq_comm]
  have hs := sum_le_sum step
  rw [← mul_sum,← mul_sum,sums q,sums (fun x => x)] at hs
  exact hs

/-- Grid comparison from the actual 20-subdivision construction and optimality.
The competitor is any matrix in the box, not necessarily a minimizer. -/
theorem grid_bound (D : Mat ι) (hB : B.Nonempty) (hn : ∀ x ∈ B, 0 ≤ x)
    (hd : ∀ e, max 0 (D e) ∈ B) {p : Law ι} (hp : Optimal (mesh B) D p)
    (hV : V ∈ box ι (B.min' hB) (B.max' hB)) :
    39 * cost (mesh B) D p ≤ 40 * loss D V := by
  obtain ⟨W,hw,ho⟩ := minimum D (B.min'_le _ (B.max'_mem hB))
  obtain ⟨q,hmono,hm,hf,hq⟩ := nearest hB
  have hfz : Feasible (mesh B) (atom (q ∘ W)) := by
    refine atom_feasible (hw.2.1.map _ hmono) (fun e => hm _) ?_
    intro i s hs
    rw [Function.comp_apply,hw.2.2,hf _ (B.min'_mem hB)]
    exact mesh_lower (l := B.min' hB) (fun x hx => B.min'_le x hx) _ hs
  have he := hp.2 _ hfz
  rw [atom_cost (V := q ∘ W) D (fun _ => hm _)] at he
  linarith only [he,grid_loss D hB hn hd hw ho q hf hq,ho V hV]

#print axioms atom_feasible
#print axioms grid_loss
#print axioms grid_bound
end Fit
end
end

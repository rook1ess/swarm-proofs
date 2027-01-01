module
public import Swarm.Blocks

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} {P : Forest ι}

theorem rect_congr (a b : List ι) {x y : Mat ι} (h : ∀ i ∈ a, ∀ j ∈ b, x (i,j) = y (i,j)) :
    rect a b x = rect a b y := by
  unfold rect
  congr 1
  apply List.map_congr_left
  intro i hi
  exact congrArg List.sum (List.map_congr_left (h i hi))

theorem rect_ite (a b : List ι) (x : Mat ι) (r : ι × ι → Prop) [DecidablePred r]
    (h : (∃ i ∈ a, ∃ j ∈ b, r (i,j)) → (∀ i ∈ a, ∀ j ∈ b, r (i,j)) ∧ rect a b x ≤ 0) :
    rect a b (fun e => if r e then x e else 0) ≤ 0 := by
  by_cases ht : ∃ i ∈ a, ∃ j ∈ b, r (i,j)
  · obtain ⟨hs,hx⟩ := h ht
    exact (rect_congr a b (y := x) fun i hi j hj => ite_eq_left (hs i hi j hj)).le.trans hx
  · rw [rect_congr a b (y := fun _ => 0)
        (fun i hi j hj => ite_eq_right (fun he => ht ⟨i,hi,j,hj,he⟩))]
    simp [rect]

variable [DecidableEq ι] [Fintype ι]
theorem Partition.sum (h : Partition P) (g : ι → ℝ) :
    ∑ i, g i = ∑ a ∈ P, (a.map g).sum := by
  have eq : (univ : Finset ι) = P.biUnion List.toFinset := by
    ext i; simp [h.cover i]
  have d : (P : Set (List ι)).PairwiseDisjoint List.toFinset := by
    intro a ha b hb hn
    exact disjoint_left.mpr fun i hi hj =>
      hn (h.uniq ha hb (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  rw [eq,sum_biUnion d]
  exact sum_congr rfl fun a ha => List.sum_toFinset g (h.nd a ha)

theorem Partition.blocks (h : Partition P) (g : Mat ι)
    (hb : ∀ a ∈ P, ∀ b ∈ P, rect a b g ≤ 0) : ∑ e, g e ≤ 0 := by
  rw [Fintype.sum_prod_type,h.sum]
  apply sum_nonpos
  intro a ha
  rw [← List.sum_toFinset _ (h.nd _ ha)]
  simp_rw [h.sum (fun j => g (_,j))]
  rw [sum_comm]
  apply sum_nonpos
  intro b hb'
  rw [List.sum_toFinset _ (h.nd _ ha)]
  exact hb _ ha _ hb'

variable {p : Law ι} {L : Finset ℝ} {f : ℝ → Forest ι} {U : Mat ι}

/-- (7) after multiplying by 10. The boundary s=t is included. -/
theorem seven (hp : Feasible L p) (l : Layers (tail L p) L f) (c : Cut L f U)
    {s t : ℝ} (hs : s ∈ L) (ht : t ∈ L) (hst : s ≤ t) :
    (∑ e, if t < U e then bias (1-tail L p s e) else 0) ≤ 0 := by
  have g := l.good _ hs
  have tr := (l.good _ ht).toPartition
  have k := l.nest _ hs _ ht hst
  apply g.toPartition.blocks
  intro a ha b hb
  apply rect_ite a b (fun e => bias (1-tail L p s e)) (fun e => t < U e)
  rintro ⟨i,hi,j,hj,hh⟩
  have hn : ¬ Same (f t) i j := fun h => (not_le.mpr hh) ((c.iff_same _ ht i j).mpr h)
  constructor
  · intro v hv w hw
    exact lt_of_not_ge fun he => hn (tr.trans (k i v ⟨a,ha,hi,hv⟩)
      (tr.trans ((c.iff_same _ ht v w).mp he) (k w j ⟨b,hb,hw,hj⟩)))
  · have hab : a ≠ b := by
      rintro rfl
      exact hn (k i j ⟨_,ha,hi,hj⟩)
    apply apart (g.hist _ ha) (g.hist _ hb) (hp.semi _ hs)
    exact fun h => l.stop _ hs a b ⟨ha,hb,hab,h⟩

/-- (8), with diagonal and both orientations counted. -/
theorem eight (hp : Feasible L p) (l : Layers (tail L p) L f) (c : Cut L f U)
    {s t : ℝ} (hs : s ∈ L) (ht : t ∈ L) (hst : s ≤ t) :
    (∑ e, if U e ≤ s then bias (tail L p t e) else 0) ≤ 0 := by
  have g := l.good _ hs
  apply g.toPartition.blocks
  intro a ha b hb
  apply rect_ite a b (fun e => bias (tail L p t e)) (fun e => U e ≤ s)
  rintro ⟨i,hi,j,hj,hh⟩
  obtain ⟨d,hd,hi',hj'⟩ := (c.iff_same _ hs i j).mp hh
  have eq := (g.uniq ha hd hi hi').trans (g.uniq hd hb hj' hj)
  subst b
  exact ⟨fun v hv w hw => (c.iff_same _ hs v w).mpr ⟨a,ha,hv,hw⟩,
    within ((g.hist _ ha).mono (hp.anti hst)) (hp.semi _ ht)⟩

#print axioms seven
#print axioms eight
end Fit
end
end

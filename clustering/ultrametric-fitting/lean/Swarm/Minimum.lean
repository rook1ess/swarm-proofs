module
public import Swarm.Mesh

@[expose] public section
noncomputable section
namespace Fit
open Finset Filter Topology
variable {ι : Type} {a b v : ℝ} {V : Mat ι}

theorem Strong.mapOn (h : Strong V) (g : ℝ → ℝ)
    (hg : ∀ e e', V e ≤ V e' → g (V e) ≤ g (V e')) : Strong (g ∘ V) := by
  refine ⟨fun i j => congrArg g (h.sym i j),?_⟩
  intro i j k
  rcases le_max_iff.mp (h.tri i j k) with h₁ | h₁
  · exact le_max_of_le_left (hg _ _ h₁)
  · exact le_max_of_le_right (hg _ _ h₁)

theorem Strong.map (h : Strong V) (g : ℝ → ℝ) (hg : Monotone g) : Strong (g ∘ V) :=
  h.mapOn g fun _ _ h => hg h

/-- The auxiliary diagonal is the least allowed height. -/
def box (ι : Type) (a b : ℝ) : Set (Mat ι) :=
  Set.Icc (fun _ => a) (fun _ => b) ∩ {W | Strong W ∧ ∀ i, W (i,i) = a}

variable [Fintype ι]

theorem compact_box (ι : Type) [Fintype ι] (a b : ℝ) : IsCompact (box ι a b) := by
  apply isCompact_Icc.inter_right
  rw [show {W : Mat ι | Strong W ∧ ∀ i, W (i,i) = a} =
      {W | ∀ i j, W (i,j) = W (j,i)} ∩ {W | ∀ i j k, W (i,j) ≤ max (W (i,k)) (W (k,j))} ∩
      {W | ∀ i, W (i,i) = a} by
        ext W; exact and_congr ⟨fun h => ⟨h.sym,h.tri⟩,fun h => ⟨h.1,h.2⟩⟩ Iff.rfl]
  simp only [Set.ofPred_forall]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply _) (continuous_apply _)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le (continuous_apply _) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const

theorem minimum (D : Mat ι) (hab : a ≤ b) :
    ∃ W ∈ box ι a b, ∀ Z ∈ box ι a b, loss D W ≤ loss D Z := by
  have ne : (box ι a b).Nonempty :=
    ⟨fun _ => a,⟨le_rfl,fun _ => hab⟩,⟨fun _ _ => rfl,fun _ _ _ => le_max_left ..⟩,
      fun _ => rfl⟩
  have hc : Continuous (loss D) := by unfold loss; fun_prop
  obtain ⟨W,hw,ho⟩ := (compact_box ι a b).exists_isMinOn ne hc.continuousOn
  exact ⟨W,hw,fun Z hz => ho hz⟩

def move (v y w : ℝ) := if w = v then y else w

theorem move_valid (h : V ∈ box ι a b) (ha : a < v) (hb : v < b) :
    ∀ᶠ y in 𝓝 v, move v y ∘ V ∈ box ι a b := by
  have hlo : ∀ᶠ y in 𝓝 v, ∀ e, V e < v → V e < y := by
    apply eventually_all.mpr
    intro e
    by_cases k : V e < v
    · exact (eventually_gt_nhds k).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (k h).elim
  have hhi : ∀ᶠ y in 𝓝 v, ∀ e, v < V e → y < V e := by
    apply eventually_all.mpr
    intro e
    by_cases k : v < V e
    · exact (eventually_lt_nhds k).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (k h).elim
  filter_upwards [hlo,hhi,eventually_gt_nhds ha,eventually_lt_nhds hb] with y lo hi ha' hb'
  refine ⟨⟨fun e => ?_,fun e => ?_⟩,h.2.1.mapOn _ ?_,fun i => ?_⟩
  · change a ≤ move v y (V e)
    unfold move; split
    · exact ha'.le
    · exact h.1.1 e
  · change move v y (V e) ≤ b
    unfold move; split
    · exact hb'.le
    · exact h.1.2 e
  · intro i j hij
    unfold move
    split_ifs with he he' he'
    · exact le_rfl
    · exact (hi j (by grind)).le
    · exact (lo i (by grind)).le
    · exact hij
  · simp [move,h.2.2 i,ha.ne]

/-- Perturb a whole interior height class. The first-order condition is derived
from optimality on a compact set, including ties and multiplicity. -/
theorem bucket_mean (D : Mat ι) (h : V ∈ box ι a b)
    (ho : ∀ W ∈ box ι a b, loss D V ≤ loss D W) (ha : a < v) (hb : v < b) :
    ∑ e with V e = v, (D e - v) = 0 := by
  let F := fun y => loss D (move v y ∘ V)
  have hl : IsLocalMin F v := by
    have he : move v v ∘ V = V := by ext e; simp [move]; exact Eq.symm
    filter_upwards [move_valid h ha hb] with y hy
    change loss D (move v v ∘ V) ≤ loss D (move v y ∘ V)
    rw [he]
    exact ho _ hy
  have hd : HasDerivAt F (∑ e, if V e = v then (-2) * (D e - v) else 0) v := by
    unfold F loss
    apply HasDerivAt.fun_sum (A := fun e y => (move v y (V e) - D e)^2)
    intro e _
    by_cases he : V e = v
    · simp only [move,he,↓reduceIte]
      convert ((hasDerivAt_id' v).sub_const (D e)).fun_pow 2 using 1
      norm_num; ring
    · simp only [move,he,↓reduceIte]
      exact hasDerivAt_const ..
  have hz := hl.hasDerivAt_eq_zero hd
  rw [← sum_filter,← mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

#print axioms minimum
#print axioms bucket_mean
end Fit
end
end

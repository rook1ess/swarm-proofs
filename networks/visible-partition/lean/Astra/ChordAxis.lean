module

public import Astra.Chord

@[expose] public section
noncomputable section
namespace Astra
variable {L : Type} [Fintype L]

abbrev Axis (L : Type) [Fintype L] := {u : L → ℝ // ∑ i, u i^2 = 1}
abbrev Frame (L : Type) [Fintype L] := Msg L × Axis L

instance axisCompact : CompactSpace (Axis L) := by
  change CompactSpace ↥{v : L → ℝ | ∑ i, v i^2 = 1}
  apply isCompact_iff_compactSpace.mp
  let s := Set.Icc (fun _ : L => (-1:ℝ)) (fun _ => (1:ℝ))
  have hc : IsCompact s := isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx
  have hv i : x i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun a => x a^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hx
  exact ⟨fun i => by nlinarith [hv i],fun i => by nlinarith [hv i]⟩

def along (x y : Msg L) (h : 0 < chordSq x y) : Axis L :=
  ⟨fun i => (y.val i-x.val i)/Real.sqrt (chordSq x y), by
    simp only [div_pow,Real.sq_sqrt h.le,← Finset.sum_div]
    exact div_self h.ne'⟩

theorem along_eq (x y : Msg L) (h : 0 < chordSq x y) (i : L) :
    Real.sqrt (chordSq x y)*(along x y h).val i = y.val i-x.val i :=
  mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne'

namespace Sym
variable [Nontrivial L] (S : Sym L)

def strength := S.r*qreal L
theorem strength_pos : 0 < S.strength := mul_pos S.hr.1 (qpos L)

def axisPair (x y : Frame L) :=
  S.strength*(S.link x.1 y.1*(∑ i, x.2.val i*y.2.val i) -
    S.strength*(∑ i, x.2.val i*y.1.val i)*(∑ i, x.1.val i*y.2.val i))

omit [Nontrivial L] in
theorem axis_cont : Continuous (Function.uncurry S.axisPair) := by
  have h₁ (i : L) : Continuous (fun v : Frame L => v.1.val i) :=
    (coord_cont i).comp continuous_fst
  have h₂ (i : L) : Continuous (fun v : Frame L => v.2.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).comp continuous_snd
  have hh : Continuous (fun z : Frame L × Frame L => S.link z.1.1 z.2.1) :=
    S.link_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  apply continuous_const.mul
  exact (hh.mul (continuous_finsetSum _ fun i _ => ((h₂ i).comp continuous_fst).mul
    ((h₂ i).comp continuous_snd))).sub ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((h₂ i).comp continuous_fst).mul ((h₁ i).comp continuous_snd))).mul
    (continuous_finsetSum _ fun i _ => ((h₁ i).comp continuous_fst).mul ((h₂ i).comp continuous_snd)))

theorem axis_self (x : Frame L) : S.strength*S.lower ≤ S.axisPair x x := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.2.val x.1.val
  have hr : (∑ i, x.2.val i*x.1.val i) = ∑ i, x.1.val i*x.2.val i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [x.2.property,one_mul,hr] at he
  unfold axisPair
  rw [hr,show (∑ i, x.2.val i*x.2.val i) = 1 by simp only [← sq]; exact x.2.property,mul_one]
  apply mul_le_mul_of_nonneg_left _ S.strength_pos.le
  have hv := mul_le_mul_of_nonneg_left he S.strength_pos.le
  simp only [sq,strength] at hv
  unfold link lower strength
  linarith only [hv]

theorem axis_cover :
    ∃ T : Finset (Frame L), ∃ G : Frame L → Frame L → Prop,
      (∀ u, ∃ c ∈ T, G c u) ∧
      ∀ c u v, G c u → G c v → S.strength*S.lower/2 ≤ S.axisPair u v := by
  have h := mul_pos S.strength_pos S.lower_pos
  obtain ⟨T,hT⟩ := finite_rows (g := S.axisPair) S.axis_cont
    (show 0 < S.strength*S.lower/4 by positivity)
  refine ⟨T,fun c u => ∀ w, |S.axisPair u w-S.axisPair c w| < S.strength*S.lower/4,hT,?_⟩
  intro c u v hu hv
  linarith only [(abs_lt.mp (hu v)).1,(abs_lt.mp (hv v)).2,S.axis_self v]

end Sym
end Astra

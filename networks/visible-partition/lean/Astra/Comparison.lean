module

public import Astra.NoContact

@[expose] public section
noncomputable section
namespace Astra.Comp
open Filter Topology
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {n m : ℕ} [NeZero n] [NeZero m] {t T β δ σ R : ℝ}

structure Regime (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (T β δ σ R : ℝ) : Prop where
  conditions : Ready S n R T (contactConst S.markBound σ) σ δ
  ratio : 0 < σ
  low : σ*n ≤ m
  high : m ≤ n
  window : S.markBound/m ≤ δ
  quad : 0 < β
  tol : 0 < δ
  limit : 1 ≤ R
  boundary : 4*T*S.markBound ≤ β*(R-1)^2
  size : (β+1)*unitRate n ≤ δ
  price : (R+6)*unitRate n*S.markBound ≤ δ

namespace Side
variable (a : Side)

def scores (S : Sym L) (n m : ℕ) [NeZero n] [NeZero m] (T β δ R : ℝ) :=
  {z : ℝ | ∃ x : State S n, x.mass ≤ R ∧ ∃ j, j ≤ 6*m ∧
    ∃ t ∈ Set.Icc (0:ℝ) T, z = a.objective m β δ x j t}

theorem objective_le (h : Regime S n m T β δ σ R) {x : State S n} (hx : x.mass ≤ R)
    {j : ℕ} (hj : j ≤ 6*m) (ht : t ∈ Set.Icc 0 T) :
    a.objective m β δ x j t ≤ δ + unitRate n^2 := by
  let U := a.scores S n m T β δ R
  have hreg := h.conditions.regular
  have hb : BddAbove U := by
    refine ⟨δ + 4*T*S.markBound,?_⟩
    rintro z ⟨y,hy,i,hi,v,hv,rfl⟩
    have he := a.obj_cap y h.quad.le h.tol.le hv.1 (S.regular_down hreg hv.2) hy hi h.high h.price
    linarith [mul_le_mul_of_nonneg_right hv.2 S.markBound_pos.le,
      mul_nonneg h.quad.le (sq_nonneg y.mass)]
  have hmem : a.objective m β δ x j t ∈ U := ⟨x,hx,j,hj,t,ht,rfl⟩
  by_contra! hl
  have hm := le_csSup hb hmem
  have he : sSup U - unitRate n^2 < sSup U := sub_lt_self _ (pow_pos (unitRate_pos n) 2)
  obtain ⟨z,⟨y,hy,i,hi,v,hv,rfl⟩,hp⟩ := exists_lt_of_lt_csSup
    (show U.Nonempty from ⟨_,hmem⟩) he
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨v,hv⟩
    (a.obj_cont (β := β) (δ := δ) (m := m) y hreg i)
  have hu' : a.objective m β δ y i v ≤ a.objective m β δ y i u := hmax hv
  refine a.no_maximum y h.conditions h.ratio h.low h.high h.window h.quad h.tol h.limit
    h.boundary h.size h.price hy hi hu (by linarith) ?_ (fun _ h' => hmax h')
  intro z hz l hl'
  have hs : a.objective m β δ z l u ≤ sSup U := le_csSup hb ⟨z,hz,l,hl',u,hu,rfl⟩
  linarith

theorem compare_empty (h : Regime S n m T β δ σ R) (ht : t ∈ Set.Icc 0 T) :
    a.raw (start S n) t 0 - a.flip.raw (start S n) t 0 ≤
      δ + unitRate n^2 + (4*β*T^2 + 8*δ*T) + (m:ℝ)/n*(5*S.markBound+4) := by
  let x := start S n
  have hx : x.mass = 0 := rfl
  have he := a.objective_le h (x := x) (hx.le.trans (zero_le_one.trans h.limit))
    (j := 0) (Nat.zero_le _) ht
  have hg := (a.flip.smooth_gap (m := m) x ht.1 (S.regular_down h.conditions.regular ht.2) 0).2
  rw [objective,hx,penalty_zero,wall] at he
  have hh : (4*(S.markBound+1)*m)/n + m*S.markBound/n =
      (m:ℝ)/n*(5*S.markBound+4) := by ring
  have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) h.quad.le
  change a.raw x t 0 - a.flip.raw x t 0 ≤ _
  linarith [mul_le_mul_of_nonneg_left ht.2 h.tol.le]

theorem raw_graph (ht : t ∈ Set.Icc 0 T) (hr : S.regular n T) :
    graph.raw (start S n) t 0 = S.D n t :=
  (S.scaled_start _ ht.1 (S.regular_down hr ht.2)).trans (S.enrich_empty t)

theorem raw_field (ht : 0 ≤ t) : field.raw (start S n) t 0 = S.F t :=
  (S.analytic_zero n _ t).trans (S.free_empty ht)

end Side

theorem compare (h : Regime S n m T β δ σ R) (ht : t ∈ Set.Icc 0 T) :
    |S.D n t - S.F t| ≤
      δ + unitRate n^2 + (4*β*T^2 + 8*δ*T) + (m:ℝ)/n*(5*S.markBound+4) := by
  rw [← Side.raw_graph ht h.conditions.regular,← Side.raw_field (n := n) ht.1]
  exact abs_sub_le_iff.mpr ⟨Side.graph.compare_empty h ht,Side.field.compare_empty h ht⟩

end Astra.Comp

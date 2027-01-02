module

public import Astra.RateScore

@[expose] public section
noncomputable section
namespace Astra.Comp
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}

def opening (S : Sym L) (T : ℝ) := (2*T+1)*S.markBound

omit [DecidableEq L] in
theorem opening_pos (S : Sym L) (hT : 0 ≤ T) : 0 < opening S T := by
  have := S.markBound_pos
  unfold opening
  positivity

namespace Side
variable (a : Side) (x : State S n)

theorem score_inside (h : Scale S n m T R K) (ht : t ∈ Set.Icc 0 T)
    (hp : 0 < a.score x m T R K j t) : x.reach T t j ≤ 1 := by
  by_contra! he
  have hh := Ramp.outside (x.reach T t j) h.horizon ht.2 S.markBound_pos.le (scale_one n) he.le
  exact (not_le.mpr hp) ((a.score_cap x h ht).trans (sub_nonpos.mpr hh))

theorem score_bound (h : Scale S n m T R K) (ht : t ∈ Set.Icc 0 T) :
    a.score x m T R K j t ≤ opening S T + 4*n*t*S.markBound := by
  have hb := S.markBound_pos
  have ht' := ht.1
  rcases le_or_gt (a.score x m T R K j t) 0 with hv|hv
  · exact hv.trans (add_nonneg (opening_pos S h.horizon).le (by positivity))
  have hh := a.score_inside x h ht hv
  have hc : 0 ≤ x.priceAt T t j :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (guard_pos S h.horizon).le (sq_nonneg _))
  apply (a.score_cap x h ht).trans
  exact (sub_le_self _ hc).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (by linarith only [hh,ht'] : x.reach T t j+2*T-2*t ≤ 2*T+1) hb.le) _)

structure Peak (a : Side) (x : State S n) (m : ℕ) [NeZero m] (T R K : ℝ)
    (j : ℕ) (t : ℝ) : Prop where
  scale : Scale S n m T R K
  built : Constructed x
  time : t ∈ Set.Ioc 0 T
  inside : x.reach T t j ≤ 1
  near : ∀ y : State S n, Constructed y → ∀ i, a.score y m T R K i t ≤
    a.score x m T R K j t + 1/R^2
  top : ∀ u ∈ Set.Icc 0 T, a.score x m T R K j u ≤ a.score x m T R K j t

theorem peak_of_large (h : Scale S n m T R K) (hx : Constructed x)
    (ht : t ∈ Set.Icc 0 T) (hp : opening S T+1/R^2 < a.score x m T R K j t) :
    ∃ (y : State S n) (i : ℕ) (u : ℝ), Peak a y m T R K i u := by
  let U := {r : ℝ | ∃ (y : State S n), Constructed y ∧
    ∃ (i : ℕ) (v : ℝ), v ∈ Set.Icc 0 T ∧ r = a.score y m T R K i v}
  have hb : BddAbove U := by
    refine ⟨opening S T + 4*n*T*S.markBound,?_⟩
    rintro _ ⟨y,_,i,v,hv,rfl⟩
    apply (a.score_bound y h hv).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv.2 (by positivity)) S.markBound_pos.le) _
  have hm : a.score x m T R K j t ∈ U := ⟨x,hx,j,t,ht,rfl⟩
  have hr : 0 < R := by linarith [h.root]
  have he := sub_lt_self (sSup U) (show 0 < 1/R^2 by positivity)
  obtain ⟨_,⟨y,hy,i,v,hv,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (show U.Nonempty from ⟨_,hm⟩) he
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn ⟨v,hv⟩ (a.score_cont y h i)
  have hh' : a.score y m T R K i v ≤ a.score y m T R K i u := hu' hv
  have ha : opening S T < a.score y m T R K i u := by
    linarith only [hh,hh',le_csSup hb hm,hp]
  have ht' : 0 < u := by
    refine lt_of_le_of_ne hu.1 ?_
    rintro rfl
    have hv' := a.score_bound (j := i) y h hu
    simp only [mul_zero,zero_mul,add_zero] at hv'
    exact ha.not_ge hv'
  refine ⟨y,i,u,h,hy,⟨ht',hu.2⟩,a.score_inside y h hu
    ((opening_pos S h.horizon).trans ha),?_,fun _ hz => hu' hz⟩
  intro z hz k
  have hs : a.score z m T R K k u ≤ sSup U := le_csSup hb ⟨z,hz,k,u,hu,rfl⟩
  linarith only [hs,hh,hh']

end Side
end Astra.Comp

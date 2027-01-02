module

public import Astra.PeakExclude
public import Astra.OffCritical

@[expose] public section
noncomputable section
namespace Astra
open Grid Filter Topology FiniteLaw

namespace Comp
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}

def rateBound (S : Sym L) (T K : ℝ) := opening S T+1+2*K+K*T

namespace Side
variable (a : Side)

theorem zero_spline (m : ℕ) [NeZero m] (x : State S n) (t : ℝ) :
    a.smoothLine x m t 0 = a.line x t 0 := by
  simp [smoothLine,spline,av,time,interp]

omit [DecidableEq L] in
theorem zero_wall (n : ℕ) [NeZero n] (ht : t ≤ T) :
    (start S n).priceAt T t 0 = 0 := by
  have hh : (start S n).mass = 0 := rfl
  have he : (start S n).reach T t 0 ≤ 0 := by
    rw [State.reach_eq,hh]
    simp
    linarith
  change (n:ℝ)*(guardCost S T*(max 0 ((start S n).reach T t 0))^2) = _
  rw [max_eq_left he]; ring

theorem compare_rate (h : Scale S n m T R K) (hk : excludes S T K) (ht : t ∈ Set.Icc 0 T) :
    R*(a.raw (start S n) t 0 - a.flip.raw (start S n) t 0) ≤ rateBound S T K := by
  have hb : a.score (start S n) m T R K 0 t ≤ opening S T+1/R^2 := by
    by_contra! he
    obtain ⟨_,_,_,hp⟩ := a.peak_of_large _ h Constructed.empty ht he
    exact hk hp
  rw [score,zero_spline,zero_wall _ ht.2,zero_add,line,line,← mul_sub] at hb
  have hr : 1 ≤ R := by linarith [h.root]
  have hp := zero_lt_one.trans_le hr
  have hh := (Width.toll_bound hp h.toll 0).2
  have he : (n:ℝ)*(K/R) = K*R := by rw [← h.square]; field_simp
  rw [he,h.square] at hb
  have hl := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg h.toll hp.le)
  have hu := mul_le_mul_of_nonneg_right hr (opening_pos S h.horizon).le
  have hi : 1/(n:ℝ) ≤ 1 := unitRate_le n
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq,h.square]
  unfold rateBound
  linarith only [hh,hl,hu,hb,hi,hr]

end Side

theorem compare_uniform (h : Scale S n m T R K) (hk : Side.excludes S T K)
    (ht : t ∈ Set.Icc 0 T) :
    |R*(S.D n t - S.F t)| ≤ rateBound S T K := by
  rw [← Side.raw_graph ht h.regular,← Side.raw_field (n := n) ht.1,
    mul_sub,abs_sub_le_iff,← mul_sub,← mul_sub]
  exact ⟨Side.graph.compare_rate h hk ht,Side.field.compare_rate h hk ht⟩

end Comp

namespace Sym
open Astra.Comp
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

/-- A uniform square-root bound for finite Bernoulli graphs, all the way
    down to degree zero and including every moving critical window. -/
theorem uniform_kl : S.UniformKL := by
  intro T ht
  obtain ⟨K,hK,hk⟩ := Side.no_peak S ht.le
  have hb := opening_pos S ht.le
  refine ⟨rateBound S T K,by unfold rateBound; positivity,?_⟩
  filter_upwards [S.regular_eventually T,eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp tendsto_size).eventually (eventually_ge_atTop 12)]
    with k hr h₁ h₂
  let m := ⌈(2*T+1)*(↑(k+1:ℕ):ℝ)⌉₊+1
  let : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have hm : (2*T+1)*((k+1:ℕ):ℝ) ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hs : Scale S (k+1) m T (Real.sqrt (k+1:ℕ)) K :=
    ⟨ht.le,by omega,hr,h₂,Real.sq_sqrt (Nat.cast_nonneg _),hm,hK.le⟩
  exact fun t h => compare_uniform hs hk h

end Sym
end Astra

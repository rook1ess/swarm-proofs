module

public import Astra.SplineData

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
    {n : ℕ} [NeZero n] {t M C T ε : ℝ} (a : Side) (x : State S n)
    (s : Small (t/n) S.upper) (m : ℕ) [NeZero m] (j : ℕ)

theorem smoothLine_cont (hr : S.regular n T) :
    ContinuousOn (fun t => a.smoothLine x m t j) (Set.Icc 0 T) := by
  unfold smoothLine spline av expect
  apply continuousOn_finsetSum
  intro z _
  simp only [interp_eq,line]
  exact continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul
    (a.raw_cont x hr _))).add (continuousOn_const.mul (continuousOn_const.mul (a.raw_cont x hr _))))

variable (hx : Constructed x) (hn : 2 ≤ n) (hc : S.MarkedEstimate M C)
    (hC : 0 ≤ C) (ht : 0 < t) (hε : 0 < ε) (hj : 1 ≤ j)
    (hh : ∀ i ≤ 3*j+1, Fits M t (x.supply.noise n i))

def cell (C ε : ℝ) (z : Node m) :=
  let i := index m j z.val
  a.height x s i-span (a.gradient x s) 4 i-C*(a.expense x s i+a.expense x s (i+1))-ε

include hx hn hc hC ht hε hj hh in
theorem cell_lower (z : Node m) :
    ∀ᶠ u in 𝓝[<] t, n*(t-u)*a.cell x s m j C ε z ≤
      interp (a.line x t) (time m j z.val)-interp (a.line x u) (time m j z.val) := by
  let i := index m j z.val
  have hi : i ∈ Set.Icc j (3*j) := index_bounds m j z.property
  have hp := a.point_lower x s hx hn hc ht hε i (hj.trans hi.1) (hh _ (by have := hi.2; omega))
  have hq := a.point_lower x s hx hn hc ht hε (i+1) (by omega)
    (hh _ (Nat.succ_le_succ hi.2))
  rw [Nat.add_sub_cancel] at hq
  have hs := a.curve x s ht.le
  have he := (a.height_between x s ht.le (Nat.sub_le i 1)).2
  have hv : a.height x s i - a.height x s (i-1) ≤ span (a.gradient x s) 4 i :=
    he.trans (sub_le_sub (hs.mono (by omega)) (hs.mono (by omega)))
  have ha := mul_nonneg hC (a.expense_bounds x s i).1
  have hb := mul_nonneg hC (a.expense_bounds x s (i+1)).1
  filter_upwards [hp,hq,eventually_mem_nhdsWithin] with u hu hw hlt
  have htu := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr (le_of_lt hlt))
  rw [← neg_le_neg_iff,neg_sub]
  apply interp_upper ((Nat.cast_nonneg _).trans (time_bounds m j z.property).1)
  · rw [le_neg,neg_sub]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ htu) hu
    change a.height x s i-span (a.gradient x s) 4 i-C*(a.expense x s i+a.expense x s (i+1))-ε ≤ _
    linarith only [hb,hv]
  · rw [le_neg,neg_sub]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ htu) hw
    change a.height x s i-span (a.gradient x s) 4 i-C*(a.expense x s i+a.expense x s (i+1))-ε ≤ _
    linarith only [ha,hs.span_pos 4 i]

include hx hn hc hC ht hε hj hh in
theorem smooth_lower :
    ∀ᶠ u in 𝓝[<] t, n*(t-u)*(S.Hamiltonian (a.mix x s m j) + a.loss x s m j -
        widthGap m (a.gradient x s) j 4 - C*a.outlay x s m j - ε) ≤
      a.smoothLine x m t j-a.smoothLine x m u j := by
  filter_upwards [eventually_all.mpr (a.cell_lower x s m j hx hn hc hC ht hε hj hh)] with u hu
  have he := (law m).expect_mono hu
  simp only [cell,expect_mul_left,expect_sub,expect_const] at he
  unfold loss Sym.jensenLoss mix
  rw [add_sub_cancel]
  exact he

end Astra.Comp.Side

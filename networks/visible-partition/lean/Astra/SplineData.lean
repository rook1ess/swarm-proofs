module

public import Astra.PointRates

@[expose] public section
noncomputable section
namespace Astra
open Grid Supply Binary Filter Topology FiniteLaw

theorem Grid.interp_upper {v u : ℕ → ℝ} {x b : ℝ} (hx : 0 ≤ x)
    (h₁ : u ⌊x⌋₊ - v ⌊x⌋₊ ≤ b) (h₂ : u (⌊x⌋₊+1) - v (⌊x⌋₊+1) ≤ b) :
    interp u x-interp v x ≤ b := by
  rw [interp_eq,interp_eq]
  have ha := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-(x-⌊x⌋₊) by
    linarith [Nat.lt_floor_add_one x])
  have hb := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (Nat.floor_le hx))
  linarith only [ha,hb]

namespace Comp.Side
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
    {n : ℕ} [NeZero n] {t M C R ε : ℝ} (a : Side) (x : State S n)
    (s : Small (t/n) S.upper) (m : ℕ) [NeZero m] (j : ℕ)

def cloud (z : Node m) : Law L := a.point x s (index m j z.val)
def mix := lawMean (law m) (a.cloud x s m j)
def loss := S.jensenLoss (law m) (a.cloud x s m j)
def outlay := av m (fun z => a.expense x s (index m j z)+a.expense x s (index m j z+1))
def smoothLine (t : ℝ) (j : ℕ) := spline m (a.line x t) j

theorem mix_mean : Centered (a.mix x s m j) :=
  lawMean_centered _ _ (fun _ => a.point_mean x s _)

omit [NeZero m] in
theorem cloud_order (ht : 0 ≤ t) : IsOrderedLaw (a.cloud x s m j) :=
  fun z w => (le_total (index m j z.val) (index m j w.val)).imp
    (a.point_order x s ht) (a.point_order x s ht)

theorem loss_nonneg (ht : 0 ≤ t) : 0 ≤ a.loss x s m j :=
  S.jensen_nonneg _ _ (a.cloud_order x s m j ht)

theorem mix_coupling (ρ : Law L) :
    S.coupling (a.mix x s m j) ρ = av m (fun z => S.coupling (a.point x s (index m j z)) ρ) :=
  S.coupling_mix _ _ _

theorem outlay_range : a.outlay x s m j ∈ Set.Icc (0:ℝ) (2*S.riskCap) := by
  apply (law m).expect_interval
  intro z
  have h₁ := a.expense_bounds x s (index m j z.val)
  have h₂ := a.expense_bounds x s (index m j z.val+1)
  exact ⟨add_nonneg h₁.1 h₂.1,(add_le_add h₁.2 h₂.2).trans_eq (two_mul _).symm⟩

theorem cloud_variance :
    scatter (a.gradient x s) m j = (law m).covariance
      (fun z => S.coupling (a.cloud x s m j z) (reveal L))
      (fun z => S.coupling (a.cloud x s m j z) (reveal L)) := by
  rw [covariance_centered]
  simp only [scatter,center,av,sq]
  rfl

theorem smooth_mark_step (ht : 0 ≤ t) {Y : Type} [Fintype Y] (D : Direction L Y) :
    a.smoothLine (x.add D) m t j-a.smoothLine x m t j ≤
      S.coupling (a.mix x s m j) D.law + widthGap m (a.gradient x s) j 4 := by
  rw [a.mix_coupling]
  unfold smoothLine spline widthGap av
  rw [← expect_sub,← expect_add]
  apply expect_mono
  intro z
  let i := index m j z.val
  have hp (b : ℕ) (hb : b ≤ i+1) :
      a.line (x.add D) t b-a.line x t b ≤ S.coupling (a.point x s i) D.law+
        span (a.gradient x s) 4 i := by
    apply (a.point_mark x s ht b D).2.trans
    have he := S.coupling_inc (a.point_order x s ht (show b+1 ≤ i+4 by omega)) D.law_centered
    have hh := S.probe_order (a.point_order x s ht (Nat.le_add_right i 4)) D.law_centered
    have hv := (a.curve x s ht).mono (Nat.sub_le i 4)
    unfold span gradient
    unfold gradient at hv
    linarith only [he,hh,hv]
  exact interp_upper ((Nat.cast_nonneg j).trans (time_bounds m j z.property).1)
    (hp i (Nat.le_succ _)) (hp _ le_rfl)

end Comp.Side
end Astra

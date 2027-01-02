module
public import Visibility.SmoothGradient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary

/-- Finite choices in the comparison of graph and variational densities.
Their existence is independent of the graph size and old observation. -/
structure FieldParameters {L : Type*} [Fintype L] (M : SBM L) (T c : ℝ) (Z : Type) [Fintype Z] where
  d : ℝ
  b : ℝ
  low : 0 < d
  d1 : d ≤ 1
  high : 1 ≤ b
  box : ∀ a i, M.kernel a i ∈ Set.Icc d b
  δ : ℝ
  S : Finset (Msg L)
  grid : M.Grid S δ
  α : ℝ
  tol : 0 < α
  η : ℝ
  se : Small η b
  r : ℕ
  hr : 0 < r
  m : ℕ
  hm : 0 < m
  U : Side L Z
  suite : U.Suite M se (fun a i => (box a i).2) S
  length : (b+1)^2 / r ≤ α
  bit : 2*η*(b+1)^2 ≤ α
  cost : (r:ℝ) * (S.card * (2*η*(b+1)^2)) ≤ c
  slack : 4*δ + 4*α + S.card * (6*α) < c
  slope : ∀ᶠ n : ℕ in atTop, ∀ t, 0 < t → t ≤ T →
    Small (t/n) b ∧ SBM.slopeCost (L := L) d b t m n ≤ α

namespace FieldParameters
variable {L : Type*} [Fintype L] (M : SBM L) {T c : ℝ}

theorem choose_bit {b α : ℝ} (hb : 1 ≤ b) (ha : 0 < α) (hc : 0 < c) (k r : ℕ) :
    ∃ η : ℝ, Small η b ∧ 2*η*(b+1)^2 ≤ α ∧ (r:ℝ)*(k*(2*η*(b+1)^2)) ≤ c := by
  have h₀ : Tendsto (fun η : ℝ => η*b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const b
  have h₁ : Tendsto (fun η : ℝ => 2*η*(b+1)^2) (𝓝[>] 0) (𝓝 0) := by
    have h := ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).mul_const
      ((b+1)^2)
    simpa using h
  have h₂ := (h₁.const_mul (k:ℝ)).const_mul (r:ℝ)
  rw [mul_zero,mul_zero] at h₂
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,h,hb',hα,hc'⟩ := ((hp |>.and
    ((h₀.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).and
    ((h₁.eventually_lt_const ha).and (h₂.eventually_lt_const hc))))).exists
  exact ⟨η,⟨h,hb,hb'.le⟩,hα.le,hc'.le⟩

theorem exists_params (hT : 0 < T) (hc : 0 < c) :
    ∃ (Z : Type) (_inst : Fintype Z), Nonempty (FieldParameters M T c Z) := by
  obtain ⟨d₀,b,hd,hb,hw⟩ := M.two_sided_bound
  let d := min d₀ 1
  have hd' : 0 < d := lt_min hd one_pos
  have hw' (a i) : M.kernel a i ∈ Set.Icc d b :=
    ⟨(min_le_left _ _).trans (hw a i).1,(hw a i).2⟩
  let δ := c/10
  obtain ⟨S,hS⟩ := M.grid_exists (show 0 < δ by unfold δ; positivity)
  let α := c/(100*(S.card+1))
  have ha : 0 < α := by unfold α; positivity
  have hr := (tendsto_natCast_atTop_atTop.const_div_atTop ((b+1)^2)).eventually_lt_const ha
  obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop (0:ℕ)).and hr).exists
  obtain ⟨η,se,hη,hcost⟩ := choose_bit hb ha hc S.card r
  obtain ⟨Z,inst,U,hU⟩ := Side.suite_exists M se (fun a i => (hw' a i).2) S
  obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (SBM.slope_small (L := L) hT hd' hb ha)).exists
  refine ⟨Z,inst,⟨⟨d,b,hd',min_le_right _ _,hb,hw',δ,S,hS,α,ha,η,se,r,hr,m,hm,U,
    hU,hr'.le,hη,hcost,?_,hs⟩⟩⟩
  have he : α * (100*(S.card+1)) = c := div_mul_cancel₀ _ (by positivity)
  unfold δ
  linarith

end FieldParameters
end Visibility

module
public import Visibility.LoopStatistic
public import Visibility.GatedTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest NoFinest
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {w : ℕ → ℝ} {F : ℕ → ℝ}

def test (w : ℕ → ℝ) (F : ℕ → ℝ) : Test := fun n g =>
  F (level n)+mass (level n)/2 < measured w (level n) g

def SmallVariance (M : SBM L) (w : ℕ → ℝ) :=
  ∀ i, idealCount M (fun k => w k^2) (evenIndex i) ≤ Fintype.card L

theorem SmallVariance.bound (hv : SmallVariance M w) (K : ℕ) :
    predicted M (fun k => w k^2) K ≤ Fintype.card L*mass K := by
  rw [predicted,mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (hv i) (weight_pos i).le).trans_eq (mul_comm _ _)

theorem miss {X : Type*} [Fintype X] (P : FiniteLaw X) (f : X → ℝ)
    (A : X → Prop) {H B : ℝ} (hH : 1 ≤ H) (hv : P.covariance f f ≤ B*H+1)
    (hm : ∀ x, A x → H/4 ≤ |f x - P.expect f|) : prob P A ≤ 16*(B+1)/H := by
  have hu : prob P A * (H/4)^2 ≤ P.covariance f f := by
    rw [covariance_centered,prob,← expect_mul_right]
    apply expect_mono
    intro x
    rw [← sq,← sq_abs (f x - P.expect f)]
    unfold hit
    split
    · rename_i hx
      rw [one_mul]
      exact pow_le_pow_left₀ (by linarith) (hm _ hx) _
    · rw [zero_mul];exact sq_nonneg _
  have hp : 0 < H := by linarith
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (H/4)^2)]
  exact ((hu.trans hv).trans (show B*H+1 ≤ (B+1)*H by linarith)).trans_eq
    (by field_simp;ring)

theorem rare_of_gap (hw : UnitWeight w) (hv : SmallVariance M w)
    {E : Test} (he : ∀ᶠ n in atTop, ∀ g, E n g → mass (level n)/4 ≤
      |measured w (level n) g - (M.law n 1).expect (measured w (level n))|) :
    Vanishes (observe M 1) E := by
  have hm := mass_top.comp level_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hm.const_div_atTop (16*((Fintype.card L:ℝ)+1)))
    (Eventually.of_forall fun _ => prob_nonneg _ _) ?_
  filter_upwards [he,estimates M hw,hm.eventually (eventually_ge_atTop 1)] with n hn hu hh
  exact miss _ (measured w (level n)) _ hh
    (hu.2.trans (add_le_add (hv.bound _) le_rfl)) hn

theorem negative (hw : UnitWeight w) (hv : SmallVariance M w)
    (h : ∃ C : ℝ, ∀ K, predicted M w K ≤ F K+C) :
    Negative (observe M 1) (test w F) := by
  obtain ⟨C,hC⟩ := h
  apply rare_of_gap hw hv
  filter_upwards [estimates M hw,(mass_top.comp level_top).eventually
    (eventually_ge_atTop (4*(C+1)))] with n he hn
  intro g hg
  change 4*(C+1) ≤ mass (level n) at hn
  unfold test at hg
  apply le_trans _ (le_abs_self _)
  linarith only [hn,hg,(abs_le.mp he.1).2,hC (level n)]

theorem positive (hw : UnitWeight w) (hv : SmallVariance M w)
    (h : ∀ K, F K+mass K ≤ predicted M w K) :
    Positive (observe M 1) (test w F) := by
  apply rare_of_gap hw hv
  filter_upwards [estimates M hw,(mass_top.comp level_top).eventually
    (eventually_ge_atTop 4)] with n he hn
  intro g hg
  change 4 ≤ mass (level n) at hn
  change ¬ F (level n)+mass (level n)/2 < measured w (level n) g at hg
  apply le_trans _ (neg_le_abs _)
  linarith only [hn,not_lt.mp hg,(abs_le.mp he.1).1,h (level n)]

end Weighted
end Visibility

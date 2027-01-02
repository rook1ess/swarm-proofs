module
public import Visibility.SmallKL
public import Visibility.QuotientMass
public import Visibility.CanonicalPartitions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
universe u v
variable {L : Type u} {C : Type v} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {γ s t d b : ℝ}

def trimmed (γ : ℝ) (hγ : ∀ a i, γ < M.kernel a i) : SBM L where
  prior := M.prior
  full := M.full
  kernel a i := M.kernel a i - γ
  positive a i := sub_pos.mpr (hγ _ _)
  symmetric a i := by rw [M.symmetric]

theorem trim_row (hγ : ∀ a i, γ < M.kernel a i) (a : L) (i : C) :
    (M.trimmed γ hγ).row π a i =
      M.row π a i - (M.coarsePrior π).weight i * γ := by
  simp only [row,part,trimmed,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rfl

theorem trim_equitable (h : M.Equitable π) (hγ : ∀ a i, γ < M.kernel a i) :
    (M.trimmed γ hγ).Equitable π := by
  intro a i ha j
  rw [M.trim_row,M.trim_row,h _ _ ha]

theorem trim_shift (ht : 0 < t) (hst : t < s) (hg : 0 < γ) (hγ : ∀ a i, γ < M.kernel a i) :
    (M.trimmed γ hγ).Shift s M t (t/s) (t*γ) := by
  have hs := ht.trans hst
  refine ⟨⟨div_pos ht hs,(div_lt_one hs).mpr hst⟩,mul_pos ht hg,hs,ht,rfl,fun i j => ?_⟩
  simp only [trimmed]
  field_simp
  ring

theorem quotient_floor (hd : ∀ a i, d ≤ M.kernel a i) (a i : C) :
    d ≤ (M.quotient π).kernel a i := by
  apply le_trans ((M.within π a).expect_const d).symm.le
  exact expect_mono _ fun x =>
    ((M.within π i).expect_const d).symm.le.trans (expect_mono _ (hd x))

theorem small_residual (ht : 0 < t) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (he : 16*t*b^2 ≤ d) : M.WeakResidual π t := by
  intro a i
  have hl := M.quotient_floor π (fun x y => (hw x y).1) (π.val a) (π.val i)
  have hu := M.quotient_bound π (fun x y => (hw x y).2) (π.val a) (π.val i)
  have hh : |M.kernel a i - (M.quotient π).kernel (π.val a) (π.val i)| ≤ b :=
    abs_le.mpr ⟨by linarith [(hw a i).1],by linarith [(hw a i).2]⟩
  rw [← sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh 2)
    (by positivity)).trans (he.trans hl)

/-- The initial density interval, including the joint effect of arbitrary
degree heterogeneity and an arbitrary equitable merging. -/
theorem low_information (he : M.Equitable π) (ht : 0 < t) (hd : 0 < d)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hsmall : 64*t*b^2 ≤ d) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  have hγ (a i) : d/2 < M.kernel a i := (half_lt_self hd).trans_le (hw a i).1
  let N := M.trimmed (d/2) hγ
  have hu (a i) : N.kernel a i ∈ Set.Icc (d/2) b := by
    change M.kernel a i - d/2 ∈ Set.Icc (d/2) b
    constructor <;> linarith [(hw a i).1,(hw a i).2]
  have hs := M.trim_shift ht (show t < 2*t by linarith) (half_pos hd) hγ
  exact hs.information π (N.weak_kl π (M.trim_equitable π he hγ) (by positivity)
    (N.small_residual π (by positivity) (half_pos hd) hu (by linarith)))

theorem low_left :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Set.Ioc 0 T, ∀ (π : Grouping L C),
      M.Classes π (M.leftLaw t).val →
      BoundedKL (observe M t) (observe (M.quotient π) t) ∧
      Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨d,b,hd,hb,hu⟩ := M.two_sided_bound
  have hp := zero_lt_one.trans_le hb
  refine ⟨d/(64*b^2),by positivity,fun t ht π hπ => ?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 64*b^2)).mp ht.2
  exact M.low_information π (M.classes_equitable π ht.1 (M.left_max ht.1).1 hπ)
    ht.1 hd hu (by linarith)

end SBM
end Visibility

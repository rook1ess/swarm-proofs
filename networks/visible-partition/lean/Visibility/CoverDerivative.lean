module
public import Visibility.ProbeDifferences

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

namespace Covered
variable {hd : 0 < d}

theorem derivative (hb : d ≤ b) (hr : 1 ≤ r) {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    {F G H : ℝ → Dual L → ℝ}
    (cov : ∀ s ∈ Set.Icc (0:ℝ) a, Covered hd b r (F s))
    (hf : ∀ D s, s ∈ Set.Icc (0:ℝ) a → HasDerivAt (fun u => F u D) (G s D) s)
    (hg : ∀ D s, s ∈ Set.Icc (0:ℝ) a → HasDerivAt (fun u => G u D) (H s D) s)
    (hh : ∀ D s, s ∈ Set.Icc (0:ℝ) a → |H s D| ≤ C*radius D hd b r) :
    Covered hd b r (G 0) := by
  apply close
  intro ε hε
  let u := min a (ε/(C+1))
  have hu : 0 < u := lt_min ha (by positivity)
  have hl : u ≤ a := min_le_left _ _
  have hi : C*u ≤ ε := by
    have h := (le_div_iff₀ (show 0 < C+1 by positivity)).mp (show u ≤ ε/(C+1) from min_le_right _ _)
    linarith
  refine ⟨_,scale hb hr u⁻¹ (sub hb hr (cov u ⟨hu.le,hl⟩) (cov 0 ⟨le_rfl,ha.le⟩)),?_⟩
  intro D
  have hn := radius_nonneg D hd hb hr
  have he := quotient_error hu hl (mul_nonneg hc hn)
    (F := fun x => F x D) (G := fun x => G x D) (H := fun x => H x D) (hf D) (hg D) (hh D)
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_right hi hn])

theorem linear_apply {f : C(Msg L,ℝ)} (hb : d ≤ b) (hr : 1 ≤ r) (c : ℝ)
    (hf : Covered hd b r (fun D => D f)) : Covered hd b r (fun D => D (c • f)) := by
  simp only [map_smul,smul_eq_mul]
  exact scale hb hr c hf

theorem cancel {F : Dual L → ℝ} (hb : d ≤ b) (hr : 1 ≤ r) {c : ℝ} (hc : c ≠ 0)
    (hf : Covered hd b r (fun D => c*F D)) : Covered hd b r F := by
  simpa only [inv_mul_cancel_left₀ hc] using scale hb hr c⁻¹ hf

end Covered

variable [DecidableEq L]

def along (g : L → ℝ) (j : L) (c t : ℝ) (a : L) :=
  g a + t*(if a=j then c else 0)

end ReplicaMetric
end Visibility

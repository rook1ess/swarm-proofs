module
public import Visibility.FullFluctuation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

abbrev PairTest (L : Type*) [Fintype L] := C(Msg L × Msg L,ℝ)

def partialMap (F : PairTest L) : C(Msg L,ℝ) :=
  ⟨fun u => E (F.curry u),E.continuous.comp F.curry.continuous⟩

def bilinear : PairTest L →ₗ[ℝ] ℝ where
  toFun F := D (partialMap E F)
  map_add' F G := by
    have he : partialMap E (F+G) = partialMap E F+partialMap E G := by
      ext u
      change E ((F+G).curry u) = E (F.curry u)+E (G.curry u)
      rw [← map_add]
      rfl
    rw [he,map_add]
  map_smul' c F := by
    have he : partialMap E (c • F) = c • partialMap E F := by
      ext u
      change E ((c • F).curry u) = c • E (F.curry u)
      rw [← map_smul]
      rfl
    rw [he,map_smul]; rfl

theorem bilinear_bound (F : PairTest L) :
    ‖bilinear D E F‖ ≤ ‖D‖*‖E‖*‖F‖ := by
  rw [mul_assoc]
  apply (D.le_opNorm (partialMap E F)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((partialMap E F).norm_le (by positivity)).mpr
  intro u
  apply (E.le_opNorm (F.curry u)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((F.curry u).norm_le (norm_nonneg _)).mpr fun v => F.norm_coe_le_norm (u,v)

def pair : PairTest L →L[ℝ] ℝ :=
  (bilinear D E).mkContinuous _ (bilinear_bound D E)

def tensor (f l : C(Msg L,ℝ)) : PairTest L :=
  ⟨fun z => f z.1*l z.2,(f.continuous.comp continuous_fst).mul (l.continuous.comp continuous_snd)⟩

theorem pair_tensor (f l : C(Msg L,ℝ)) :
    pair D E (tensor f l) = D f * E l := by
  have he : partialMap E (tensor f l) = (E l) • f := by
    ext u
    change E ((f u) • l) = E l*f u
    rw [map_smul,smul_eq_mul,mul_comm]
  change D (partialMap E (tensor f l)) = _
  rw [he,map_smul,smul_eq_mul,mul_comm]

include hb hr in
theorem monomial_sum (k : ℕ) :
    (∑ x : Fin k → L, |D (monomial x)|) ≤ (radius D hd b r/d)*r^k := by
  have h := sheet_peak D hd hb hr (g := fun _ => d) (fun _ => ⟨le_rfl,hb⟩) k
  simp only [sheet,scalar_atom hd hb,map_smul,smul_eq_mul,abs_mul,abs_of_pos hd,
    ← Finset.mul_sum] at h
  rw [div_mul_eq_mul_div,le_div_iff₀' hd]
  exact h

end ReplicaMetric
end Visibility

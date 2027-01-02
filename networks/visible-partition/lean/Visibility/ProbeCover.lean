module
public import Visibility.FiniteCompression

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

/-- Clipping is inactive on the admissible weight box. -/
def entropyTest (hd : 0 < d) (g : L → ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => Λ (max (d/2) (linearTest g u)),by
    have hc : Continuous (fun u : Msg L => max (d/2) (linearTest g u)) :=
      continuous_const.max (linear_cont g)
    have hl := hc.log (fun _ => (lt_of_lt_of_le (half_pos hd) (le_max_left _ _)).ne')
    exact ((hc.mul hl).sub hc).add continuous_const⟩

theorem entropyTest_eval (hd : 0 < d) (hg : Box d b g) (u : Msg L) :
    entropyTest hd g u = Λ (linearTest g u) := by
  simp only [entropyTest,ContinuousMap.coe_mk,max_eq_right ((half_le_self hd.le).trans (range_mean hg u).1)]

def signal (hd : 0 < d) (S : Finset (L → ℝ)) (D : Dual L) :=
  (∑ a, |D (position a)|) + ∑ g ∈ S, |D (entropyTest hd g)|

def Covered (hd : 0 < d) (b r : ℝ) (F : Dual L → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Finset (L → ℝ)) (C : ℝ),
    (∀ g ∈ S, Box d b g) ∧ 0 ≤ C ∧
    ∀ D, |F D| ≤ ε*radius D hd b r + C*signal hd S D

theorem signal_nonneg (hd : 0 < d) (S : Finset (L → ℝ)) (D : Dual L) :
    0 ≤ signal hd S D := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem signal_mono (hd : 0 < d) {S T : Finset (L → ℝ)} (h : S ⊆ T) (D : Dual L) :
    signal hd S D ≤ signal hd T D :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _)

namespace Covered
variable {hd : 0 < d} {F G : Dual L → ℝ}

theorem add (hf : Covered hd b r F) (hg : Covered hd b r G) :
    Covered hd b r (fun D => F D+G D) := by
  classical
  intro ε hε
  obtain ⟨S,C,hS,hC,hs⟩ := hf _ (half_pos hε)
  obtain ⟨T,B,hT,hB,ht⟩ := hg _ (half_pos hε)
  refine ⟨S ∪ T,C+B,?_,add_nonneg hC hB,?_⟩
  · intro u hu
    exact (Finset.mem_union.mp hu).elim (hS u) (hT u)
  intro D
  have h₁ := mul_le_mul_of_nonneg_left (signal_mono hd (show S ⊆ S ∪ T from Finset.subset_union_left) D) hC
  have h₂ := mul_le_mul_of_nonneg_left (signal_mono hd (show T ⊆ S ∪ T from Finset.subset_union_right) D) hB
  apply (abs_add_le _ _).trans
  linarith only [hs D,ht D,h₁,h₂]

theorem abs (hf : Covered hd b r F) : Covered hd b r (fun D => |F D|) := by
  simpa only [Covered,abs_abs] using hf

theorem scale (hb : d ≤ b) (hr : 1 ≤ r) (c : ℝ) (hf : Covered hd b r F) :
    Covered hd b r (fun D => c*F D) := by
  intro ε hε
  obtain ⟨S,B,hS,hB,hs⟩ := hf (ε/(|c|+1)) (by positivity)
  refine ⟨S,|c| * B,hS,by positivity,?_⟩
  intro D
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (hs D) (abs_nonneg _)).trans
  rw [mul_add,← mul_assoc,← mul_assoc]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (radius_nonneg D hd hb hr)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem sub (hb : d ≤ b) (hr : 1 ≤ r) (hf : Covered hd b r F) (hg : Covered hd b r G) :
    Covered hd b r (fun D => F D-G D) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (scale hb hr (-1) hg)

theorem close
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Dual L → ℝ,
      Covered hd b r G ∧ ∀ D, |F D-G D| ≤ ε*radius D hd b r) :
    Covered hd b r F := by
  intro ε hε
  obtain ⟨G,hg,he⟩ := h _ (half_pos hε)
  obtain ⟨S,C,hS,hC,hs⟩ := hg _ (half_pos hε)
  refine ⟨S,C,hS,hC,?_⟩
  intro D
  have hh := abs_sub_le (F D) (G D) 0
  rw [sub_zero,sub_zero] at hh
  linarith only [hh,he D,hs D]

end Covered
end ReplicaMetric
end Visibility

module
public import Visibility.SheetTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable (D : Dual L)

omit [Fintype L] in
theorem box_path (hg : Box d b g) (hh : Box d b h) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Box d b (line g (h-g) s) := by
  intro a
  have hv := mul_nonneg hs.1 (sub_nonneg.mpr (hh a).1)
  have hu := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hg a).1)
  have hw := mul_nonneg hs.1 (sub_nonneg.mpr (hh a).2)
  have ht := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hg a).2)
  simp only [line,Pi.sub_apply,Set.mem_Icc]
  constructor <;> linarith

def meshWidth (d r : ℝ) (k : ℕ) := d / (2*(1+r))/(k+1)

theorem width_pos (hd : 0 < d) (hr : 1 ≤ r) (k : ℕ) :
    0 < meshWidth d r k := by unfold meshWidth; positivity

theorem mesh_move (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (hh : Box d b h)
    {F : (Fin k → L) → ℝ} (hf : ∀ x, |F x| ≤ 1)
    (hm : ∀ i, |h i-g i| ≤ meshWidth d r k) :
    |D (listTest hd h F)-D (listTest hd g F)| ≤ (radius D hd b r/2)*r^k := by
  let p := fun t => D (listTest hd (line g (h-g) t) F)
  let q := fun t => listSlope D hd (line g (h-g) t) (h-g) F
  have he (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt p (q t) (Set.Icc (0:ℝ) 1) t :=
    (list_deriv D hd _ _ t (box_path hg hh ht) F).hasDerivWithinAt
  have hu (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖q t‖ ≤ (radius D hd b r/2)*r^k := by
    rw [Real.norm_eq_abs]
    have hi := box_path hg hh ht
    apply (list_slope_bound D hd hi (width_pos hd hr k).le hm hf).trans
    apply (mul_le_mul_of_nonneg_left
      (add_le_add (sheet_peak D hd hb hr hi k) (sheet_peak D hd hb hr hi (k+1)))
      (by have := width_pos hd hr k; positivity : 0 ≤ (k+1:ℝ)*(meshWidth d r k/d))).trans_eq
    rw [pow_succ,meshWidth]
    have hr' := zero_lt_one.trans_le hr
    field_simp
  have ha := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le he hu
    (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) ⟨zero_le_one,le_rfl⟩
  have h₀ : line g (h-g) 0 = g := by ext; simp [line]
  have h₁ : line g (h-g) 1 = h := by ext;simp [line]
  simpa only [p,h₀,h₁,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using ha

theorem sheet_mesh (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (hh : Box d b h)
    (hm : ∀ i, |h i-g i| ≤ meshWidth d r k) :
    sheet D hd h k ≤ sheet D hd g k + (radius D hd b r/2)*r^k := by
  obtain ⟨F,hf,he⟩ := sheet_eq D hd h k
  have hv := (le_abs_self _).trans (mesh_move D hd hb hr hg hh hf hm)
  rw [he,add_comm]
  exact (sub_le_iff_le_add.mp hv).trans (add_le_add le_rfl
    ((le_abs_self _).trans (sheet_test D hd g hf)))

end ReplicaMetric
end Visibility

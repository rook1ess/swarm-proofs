module
public import Visibility.BirthSeries

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Star
variable {L : Type*} [Fintype L]

def distance₁ (u v : Msg L) := ∑ a, |u.val a - v.val a|

theorem uniform_penalty (f : C(Msg L,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Msg L, |f u - f v| ≤ ε + C * distance₁ u v := by
  let g := fun x : Msg L × Msg L => distance₁ x.1 x.2
  have hg : Continuous g := continuous_finsetSum _ fun a _ =>
    (((coord_cont a).comp continuous_fst).sub ((coord_cont a).comp continuous_snd)).abs
  have hf := ((f.continuous.comp (continuous_fst (Y := Msg L))).sub
    (f.continuous.comp continuous_snd)).abs
  have hn (x) (_ : x ∈ Set.univ) : 0 ≤ g x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he (x) (_ : x ∈ Set.univ) (hx : g x = 0) : |f x.1 - f x.2| ≤ 0 := by
    have h : x.1 = x.2 := by
      apply Subtype.ext
      funext a
      have ha : |x.1.val a - x.2.val a| ≤ g x :=
        Finset.single_le_sum (f := fun i => |x.1.val i - x.2.val i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ha.trans_eq hx) (abs_nonneg _)))
    simp [h]
  obtain ⟨c,hc,h⟩ := compact_penalty isClosed_univ hf hg hn he hε
  exact ⟨c,hc,fun u v => h (u,v) (Set.mem_univ _)⟩

def jointGap (x y : ℝ) (u v : Msg L) := ∑ a, |x * u.val a - y * v.val a|

theorem mass_gap (x y : ℝ) (u v : Msg L) : |x - y| ≤ jointGap x y u v := by
  apply le_trans _ (Finset.abs_sum_le_sum_abs (fun a => x*u.val a-y*v.val a) Finset.univ)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,u.property.2,v.property.2,
      mul_one,mul_one]

theorem root_gap (x y : ℝ) (u v : Msg L) : y * distance₁ u v ≤ 2 * jointGap x y u v := by
  have h (a) : y * |u.val a - v.val a| ≤ |x-y| * u.val a + |x*u.val a - y*v.val a| := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self y) (abs_nonneg _))
    rw [← abs_mul,mul_sub]
    apply (abs_sub_le _ (x*u.val a) _).trans
    rw [← sub_mul,abs_mul,abs_sub_comm y,abs_of_nonneg (u.property.1 a)]
  rw [distance₁,Finset.mul_sum]
  apply (Finset.sum_le_sum fun a _ => h a).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,u.property.2,mul_one,two_mul]
  exact add_le_add (mass_gap x y u v) le_rfl

theorem test_gap (f : C(Msg L,ℝ)) {ε C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ u v : Msg L, |f u-f v| ≤ ε+C*distance₁ u v)
    (x y : ℝ) (hy : 0 ≤ y) (u v : Msg L) :
    |x*f u - y*f v| ≤ (‖f‖ + 2*C) * jointGap x y u v + ε*y := by
  apply (abs_sub_le _ (y*f u) _).trans
  rw [← sub_mul,abs_mul,← mul_sub,abs_mul,abs_of_nonneg hy]
  have h := mul_le_mul (mass_gap x y u v) (show |f u| ≤ ‖f‖ from f.norm_coe_le_norm u)
    (abs_nonneg _) ((abs_nonneg _).trans (mass_gap x y u v))
  linarith [mul_le_mul_of_nonneg_left (hl u v) hy, mul_le_mul_of_nonneg_left (root_gap x y u v) hc]

end Star
end Visibility

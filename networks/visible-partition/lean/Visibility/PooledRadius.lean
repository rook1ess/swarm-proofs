module
public import Visibility.SteadyProbes

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin
variable {X Y : Type*} [Fintype X] [Fintype Y] (p : FiniteLaw X) (m : X → Law L)
  (M : SBM L) (W : Side L Y) {t : ℝ} (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

theorem pooled_gap (μ : Law L) (f : C(Msg L,ℝ)) :
    gap μ (pooled p m) f = p.expect (fun i => gap μ (m i) f) := by
  simp only [gap_eval,pooled_eval p m f.continuous,expect_sub,expect_const]

include hb hr

theorem radius_expect (D : Dual L) (A : X → Dual L)
    (he : ∀ f, D f = p.expect (fun i => A i f)) :
    radius D hd b r ≤ p.expect (fun i => radius (A i) hd b r) := by
  apply radius_le _ hd hb hr
  intro k g hg
  rw [← expect_mul_right]
  obtain ⟨F,hf,hq⟩ := sheet_eq D hd g k
  rw [hq,he]
  exact expect_mono _ fun i => (le_abs_self _).trans
    ((sheet_test (A i) hd g hf).trans (sheet_peak _ hd hb hr hg k))

theorem radius_add (A B : Dual L) :
    radius (A+B) hd b r ≤ radius A hd b r + radius B hd b r := by
  apply radius_le _ hd hb hr
  intro k g hg
  rw [add_mul]
  exact (sheet_triangle _ _ _ _ _).trans
    (add_le_add (sheet_peak _ hd hb hr hg _) (sheet_peak _ hd hb hr hg _))

theorem radius_sub (A B : Dual L) :
    radius (A-B) hd b r ≤ radius A hd b r + radius B hd b r := by
  apply radius_le _ hd hb hr
  intro k g hg
  rw [add_mul]
  exact (sheet_sub _ _ _ _ _).trans
    (add_le_add (sheet_peak _ hd hb hr hg _) (sheet_peak _ hd hb hr hg _))

theorem radius_symm (μ ν : Law L) :
    radius (gap μ ν) hd b r = radius (gap ν μ) hd b r := by
  have h (μ ν : Law L) : radius (gap μ ν) hd b r ≤ radius (gap ν μ) hd b r := by
    apply radius_le _ hd hb hr
    intro k g hg
    have he : sheet (gap μ ν) hd g k = sheet (gap ν μ) hd g k :=
      Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
    exact he.le.trans (sheet_peak _ hd hb hr hg k)
  exact le_antisymm (h _ _) (h _ _)

theorem pooled_distance (i : X) :
    radius (gap (m i) (pooled p m)) hd b r ≤
    p.expect (fun j => radius (gap (m i) (m j)) hd b r) :=
  radius_expect p hd hb hr _ _ (pooled_gap p m _)

variable (ht : 0 ≤ t)

theorem pooled_equation (hu : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    radius (errorMap M W ht (pooled p m)) hd b r ≤
      p.expect (fun i => radius (errorMap M W ht (m i)) hd b r) +
      (1+exp (t*2*b))*p.expect (fun i => radius (gap (m i) (pooled p m)) hd b r) := by
  rw [← expect_mul_left,← expect_add]
  apply le_trans (p.expect_const _).ge
  apply expect_mono
  intro i
  let μ := pooled p m
  let ν := m i
  have he : errorMap M W ht μ =
      errorMap M W ht ν + (gap μ ν - response M W ht μ ν) := by
    unfold gap response update;abel
  rw [he]
  apply (radius_add hd hb hr _ _).trans
  apply add_le_add le_rfl
  apply (radius_sub hd hb hr _ _).trans
  apply (add_le_add le_rfl (update_lip M W hd hb hr hu ht μ ν)).trans_eq
  rw [add_mul,one_mul,radius_symm hd hb hr μ ν]

end ReplicaMetric
end Visibility

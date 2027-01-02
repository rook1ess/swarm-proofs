module
public import Visibility.ClockMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) {z : ℝ}


omit [DecidableEq L] [Nonempty L] in
theorem radius_max (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    radius D hd b r ≤ ‖D‖ * b := by
  apply radius_le _ hd hb hr
  intro k g hg
  have hp := hd.le.trans hb
  exact (sheet_bound D hd hb hg k).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))

variable {X : Type*} {l : Filter X} {A : X → Dual L}

omit [DecidableEq L] [Nonempty L] in
theorem sheet_zero (hd : 0 < d) (g : L → ℝ) (k : ℕ)
    (h : ∀ f, Tendsto (fun x => A x f) l (𝓝 0)) :
    Tendsto (fun x => sheet (A x) hd g k) l (𝓝 0) := by
  have he := tendsto_finsetSum (Finset.univ : Finset (Fin k → L))
    (fun i _ => (h (atom hd g i)).abs)
  simpa only [sheet,abs_zero,Finset.sum_const_zero] using he

omit [DecidableEq L] [Nonempty L] in
theorem weak_radius (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) {C : ℝ}
    (hu : ∀ x, ‖A x‖ ≤ C) (h : ∀ f, Tendsto (fun x => A x f) l (𝓝 0)) :
    Tendsto (fun x => radius (A x) hd b r) l (𝓝 0) := by
  classical
  have hp := hd.le.trans hb
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(d/(2*(1+r))))
  have hn : b ≤ d/(2*(1+r))*N := by
    rw [mul_comm];exact (div_lt_iff₀ (by positivity)).mp hN |>.le
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun x =>
    ha.trans_le (radius_nonneg _ hd hb hr.le),?_⟩
  intro a ha
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_ge_atTop (C*b/(a/4)))
  obtain ⟨K,hK⟩ := eventually_atTop.1 hpow
  have he : ∀ᶠ x in l, ∀ k : Fin K, ∀ i : Index L N k.val,
      sheet (A x) hd (grid d b r i) k.val < a/4 :=
    eventually_all.mpr fun k => eventually_all.mpr fun i =>
      (sheet_zero hd _ _ h).eventually_lt_const (by positivity)
  filter_upwards [he] with x hx
  have hh : radius (A x) hd b r ≤ a/4+radius (A x) hd b r/2 := by
    apply radius_le _ hd hb hr.le
    intro k g hg
    rw [add_mul]
    by_cases hk : k < K
    · obtain ⟨i,hi⟩ := grid_cover hd hr.le hn hg k
      apply (sheet_mesh _ hd hb hr.le (grid_box hd hb hr.le i) hg hi).trans
      exact add_le_add ((hx ⟨k,hk⟩ i).le.trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr.le))) le_rfl
    · have hk' := (div_le_iff₀ (by positivity : 0 < a/4)).mp (hK k (le_of_not_gt hk))
      rw [mul_comm _ (a/4)] at hk'
      have hr' := radius_nonneg (A x) hd hb hr.le
      exact (sheet_bound _ hd hb hg k).trans
        ((mul_le_mul_of_nonneg_right (hu x) hp).trans
          (hk'.trans (le_add_of_nonneg_right (by positivity))))
  linarith only [hh,ha]

end ReplicaMetric
end Visibility

module
public import Visibility.FlatCross

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace LocalMoment
open Real Huber Truncation
variable {L I C : Type*} [Fintype L] [Fintype I] [Fintype C]
   {P : FiniteLaw L} {f : I → L → ℝ} {M : SBM L} {N : SBM C}
   {n : ℕ} {t d A B δ ε : ℝ}

variable {r : ℝ}

theorem coefficients {m u : ℝ} (ht : 0 < t) (hr : t < r) (hd : 0 < d)
    (ha : 1 < A) (hn : 0 < m) (hu : 2*t*d ≤ m)
    (hs : r*t*d ≤ (r-A*t)*m) (hz : 0 ≤ u) (B : ℝ) :
    t/(d*(m-t*d))*((d/r*u+m*B^2)/2) ≤ t*B^2/d+u/(2*(A*m)) := by
  have hp := ht.trans hr
  have he := zero_lt_one.trans ha
  have hh : 0 < m-t*d := by nlinarith [mul_pos ht hd]
  have hx : t*m/(2*d*(m-t*d)) ≤ t/d := by
    field_simp; linarith
  have hy : t/(2*r*(m-t*d)) ≤ 1/(2*(A*m)) := by
    field_simp; linarith
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hx (sq_nonneg B))
    (mul_le_mul_of_nonneg_right hy hz)) |>.trans_eq ?_
  · exact le_of_eq (by field_simp;ring)
  · ring

theorem sharp_cross {e : I → ℝ} (ht : 0 < t) (hr : t < r) (hd : 0 < d)
    (ha : 1 < A) (hat : A*t < r)
    (h : ∀ a b, N.kernel a b = d)
    (hdc : ∀ a b, M.kernel a b - d = ∑ i, f i a*e i*f i b)
    (he : ∀ i, r*e i^2 ≤ d) (hb : ∀ a, |M.kernel a a-d| ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : Labels n L,
      cross M N t x y ≤ exp (t*B^2/d + normSq (block f x y)/(2*(A*n))) := by
  have hv := sub_pos.mpr hat
  filter_upwards [M.channel_interior ht,eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*t*d)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r*t*d/(r-A*t)))]
    with n hc hn hu hs x y
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : 0 < (n:ℝ)-t*d := by nlinarith [mul_pos ht hd]
  apply (flat_cross h ht hd hn' hu hc x y).trans
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left
    (edge_interaction (D := fun a b => M.kernel a b-d) (ht.trans hr) hdc he hb x y)
    (show 0 ≤ t/(d*(n-t*d)) by positivity)).trans
  exact coefficients ht hr hd ha hn' hu ((div_le_iff₀' hv).mp hs)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) B

theorem flat_kl {e : I → ℝ} (ht : 0 < t) (hr : t < r) (hd : 0 < d)
    (h : ∀ a b, N.kernel a b = d)
    (hf : Features M.prior (fun x i => f i x))
    (hz : ∀ i, energy (f i) (M.rightLaw t).val = 0)
    (hdc : ∀ a b, M.kernel a b - d = ∑ i, f i a*e i*f i b)
    (he : ∀ i, r*e i^2 ≤ d) :
    BoundedKL (observe M t) (observe N t) := by
  obtain ⟨A,hA,hA'⟩ := exists_between ((one_lt_div ht).mpr hr)
  obtain ⟨B,_,hb⟩ := bounded (fun a => M.kernel a a-d)
  refine LocalMoment.compare M N ht hA hf hz ⟨t*B^2/d,1,zero_lt_one,?_⟩
  filter_upwards [sharp_cross ht hr hd hA ((lt_div_iff₀ ht).mp hA') h hdc he hb]
    with n hn x y _
  exact hn x y

end LocalMoment
end Visibility

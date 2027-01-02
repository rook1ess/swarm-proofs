module
public import Visibility.DepthFloor
public import Visibility.EdgeNoise
public import Visibility.JointVariance
public import Visibility.PinnedEnergy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {η : ℝ}

def dim (K : X → FiniteLaw Y) (A : Y → Prop) (η : ℝ) (x : X) := prob (K x) A ≤ η

omit [Fintype X] in
theorem dim_upper (K : X → FiniteLaw Y) (A : Y → Prop) (hη : 0 ≤ η) (hr : 0 < r) (x : X) :
    (K x).expect (fun y => (hit (dim K A η) x * hit A y)^r) ≤ η := by
  by_cases he : dim K A η x
  · have h (y) : (hit (dim K A η) x * hit A y)^r = hit A y := by
      by_cases hy : A y <;> simp [hit,he,hy,hr.ne']
    rw [funext h]
    exact he
  · simp [hit,he,hr.ne',hη]

omit [Fintype X] in
theorem nonempty_test {P : FiniteLaw Y} {A : Y → Prop} (h : 0 < prob P A) : ∃ x, A x := by
  by_contra! he
  unfold prob hit at h
  simp [he] at h

end NoiseFloor

namespace SBM
open NoiseFloor Real
variable {L : Type*} [Fintype L] {M N : SBM L} {n r : ℕ} {s t ρ c d η : ℝ}

theorem dim_bound (h : N.MinorAt s M t ρ c d n) (hd : 0 < d) (hr : 2 ≤ r)
    (hk : 2 ≤ r*d^2) (hη : 0 < η) (A : Graph n → Prop) (x : Labels n L) :
    N.eventAt s (dim (NoiseFloor.channel ρ c n) A (η^r)) x * M.eventAt t A x ≤ η := by
  let K := NoiseFloor.channel ρ c n
  let D := dim K A (η^r)
  have h₁ : (N.eventAt s D x * M.eventAt t A x)^r ≤ η^r := by
    have hp := minor_product (h x) hd hr hk (f := hit D) (g := hit A)
      (fun g => (hit_mem _ g).1) (fun g => (hit_mem _ g).1)
    apply hp.trans
    exact (expect_mono (N.channel s x) (dim_upper K A (pow_nonneg hη.le r)
      (show 0 < r by omega))).trans_eq (expect_const _ _)
  exact le_of_not_gt fun hg => h₁.not_gt (pow_lt_pow_left₀ hg hη.le (by omega))

theorem Shift.floor (h : N.Shift s M t ρ c) {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ A : Graph n → Prop,
      a ≤ prob (M.law n t) A →
        prob (N.law n s) (dim (NoiseFloor.channel ρ c n) A δ) ≤ z := by
  obtain ⟨d,hd,hm⟩ := h.minor
  obtain ⟨r,hr,hk⟩ := power_enough hd
  obtain ⟨D,b,hD,hb,hu⟩ := M.two_sided_bound
  have ht := h.target
  let C := 2*exp (2*t*b^2/D)
  have hc : 1 ≤ C := by
    unfold C
    linarith [one_le_exp_iff.mpr (show 0 ≤ 2*t*b^2/D by positivity)]
  have hv : 0 ≤ 2*(2*budget C) := by have := budget_pos hc; positivity
  obtain ⟨η,hη,he⟩ := floor_control hv ha hz
  refine ⟨η^r,pow_pos hη _,?_⟩
  filter_upwards [hm,small_eventually ht hb] with n hn hs A hA
  have hp := nonempty_test (ha.trans_le hA)
  rw [← N.event_mean]
  have hi : N.iid n = M.iid n := by rw [Model.iid,Model.iid,h.prior]
  rw [hi]
  have hsmall := hs.2.bound (show b ≤ b from le_rfl)
  exact he _ _ (M.eventAt t A) _
    (fun x => ⟨M.event_at_pos hD hu hs.2.pos hsmall A hp x,prob_le _ _⟩)
    (hA.trans_eq (M.event_mean _ _).symm) (M.label_variance hD hb hu ht hs.2.pos hsmall A hp)
    (fun x => ⟨prob_nonneg _ _,prob_le _ _⟩) (dim_bound hn hd hr hk hη A)

end SBM
end Visibility

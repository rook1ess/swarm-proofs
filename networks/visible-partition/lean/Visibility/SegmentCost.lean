module
public import Visibility.SegmentUniform

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M N : SBM L) (π : Grouping L C) {n : ℕ} {s t r d b : ℝ}

theorem pair_as_power (t : ℝ) (n : ℕ) (F : L → L → ℝ) :
    M.pairPower t n F = 1/(n:ℝ) * ∑ e : Edge n,
      predictionPower (M.iid n) (M.weights n)
        (fun x => F (x e.val.1) (x e.val.2)) (t/n) := by
  simp only [pairPower,Model.law,Model.post,Model.channel_eq,expect_sum,predictionPower,obsLaw,post]

theorem pair_power_mono (F : L → L → ℝ) (ht : 0 < t) (htr : t ≤ r)
    (hn : 0 < (n:ℝ)) (hv : ∀ x, Valid (M.weights n x) (r/n)) :
    M.pairPower t n F ≤ M.pairPower r n F := by
  rw [M.pair_as_power,M.pair_as_power]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    power_mono _ _ (div_pos ht hn) (div_le_div_of_nonneg_right htr hn.le) hv) (by positivity)

theorem uniform_validity (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
      ∀ x, Valid ((M.segment N hs).weights n x) (r/n) := by
  obtain ⟨d₁,b₁,h₁,g₁,w₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,h₂,_,w₂⟩ := N.two_sided_bound
  filter_upwards [small_eventually hr (g₁.trans (le_max_left _ b₂))] with n hn
  refine ⟨hn.1,fun s hs => Drift.valid (lt_min h₁ h₂) hn.2 ?_⟩
  intro x i
  exact M.segment_range N hs (a := x i.val.1) (j := x i.val.2)
    ⟨(min_le_left ..).trans (w₁ _ _).1,(w₁ _ _).2.trans (le_max_left ..)⟩
    ⟨(min_le_right ..).trans (w₂ _ _).1,(w₂ _ _).2.trans (le_max_right ..)⟩

/-- It suffices to look at the matched posterior at a single larger density
over the line segment of kernels. -/
theorem cost_comparison (h : M.prior = N.prior) (ht : 0 < t) (hr : t < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ s : ℝ, ∃ hs : s ∈ Set.Icc (0:ℝ) 1, s ∈ Set.Ioo (0:ℝ) 1 ∧
        Pin.KL (M.law n t) (N.law n t) ≤ K *
          (1+(M.segment N hs).pairPower r n (M.difference N)) := by
  obtain ⟨K,hK,hf⟩ := M.segment_uniform N h ht hr
  refine ⟨K,hK,?_⟩
  filter_upwards [hf,M.uniform_validity N (ht.trans hr)] with n hn hu
  obtain ⟨s,hs,hx,he⟩ := hn
  exact ⟨s,hs,hx,he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((M.segment N hs).pair_power_mono _ (schedule_pos ht hr hs) (schedule_range hr hs).2
      hu.1 (hu.2 s hs))) hK.le)⟩

def SegmentBound (r : ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc (0:ℝ) 1,
    s ∈ Set.Ioo (0:ℝ) 1 → (M.segment N hs).pairPower r n (M.difference N) ≤ B

theorem kl_of_segment (h : M.prior = N.prior) (ht : 0 < t) (hr : t < r)
    (hj : M.SegmentBound N r) : BoundedKL (observe M t) (observe N t) := by
  obtain ⟨K,hK,hf⟩ := M.cost_comparison N h ht hr
  obtain ⟨B,hB,hj⟩ := hj
  refine ⟨K*(1+B),by positivity,?_⟩
  filter_upwards [M.graph_full ht,N.graph_full ht,hf,hj] with n hm hn hf' hj'
  obtain ⟨s,hs,hx,he⟩ := hf'
  exact ⟨hm,hn,he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hj' s hs hx)) hK.le)⟩

theorem kl_flatten (ht : 0 < t) (hr : t < r)
    (hj : M.SegmentBound (M.flatten π) r) :
    BoundedKL (observe M t) (observe (M.quotient π) t) := by
  have he : observe (M.flatten π) t = observe (M.quotient π) t := funext (M.flatten_law π t)
  rw [← he]
  exact M.kl_of_segment _ rfl ht hr hj

theorem information_of_segment {γ u : ℝ} (ht : 0 < t) (hu : t < u) (hr : u < r)
    (hg : 0 < γ) (hγ : ∀ a i, γ < M.kernel a i)
    (hj : (M.trimmed γ hγ).SegmentBound ((M.trimmed γ hγ).flatten π) r) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) :=
  (M.trim_shift ht hu hg hγ).information π ((M.trimmed γ hγ).kl_flatten π (ht.trans hu) hr hj)

end SBM
end Visibility

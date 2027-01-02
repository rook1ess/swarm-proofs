module
public import Visibility.Residual

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Grow
theorem old_near {t : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => oldDensity n (s (n+1))) atTop (𝓝 t) := by
  have h := hs.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have he := h.sub (h.div_atTop hu)
  rw [sub_zero] at he
  convert he using 1
  funext n
  simp only [Function.comp_apply]
  linarith [old_gap n (s (n+1))]

theorem eventually_succ {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n+1)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n+1,?_⟩
  rintro (_|k) hk
  · omega
  exact hn k (by omega)

end Grow

namespace SBM
open Grow Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t ε : ℝ}

/-- Every continuous test satisfies the BP equation in mean square in the
iterated limit, including along nonconstant density sequences. -/
theorem residual_limit (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (f : C(Msg L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      M.sampleEval (s n) m n (fun μ => (M.residual t f μ)^2) ≤ ε := by
  let A := (⟨_,M.residual_cont ht.le f⟩ : C(Law L,ℝ))
  let B := ‖A‖+1
  have hB : 0 < B := by unfold B; positivity
  have hb (μ) : |M.residual t f μ| ≤ B := (A.norm_coe_le_norm μ).trans (le_add_of_nonneg_right zero_le_one)
  let δ := ε/4/B
  have hd : 0 < δ := by unfold δ; positivity
  have he := uniform_density (F := fun u μ => M.bpValue u μ f) ht
    (fun R => M.bpValue_cont R f) (old_near hs) hd
  have hT := lt_trans ht (lt_add_one t)
  have h₁ := (hs.comp (tendsto_add_atTop_nat 1)).eventually (Ioo_mem_nhds ht (lt_add_one t))
  have h₂ := (old_near hs).eventually (Ioo_mem_nhds ht (lt_add_one t))
  filter_upwards [eventually_gt_atTop (0:ℕ),M.remove_limit hT (M.witnessTest ht.le f)
    (half_pos hε),M.root_limit hT f hd] with m hm ha hr
  apply eventually_succ
  filter_upwards [eventually_gt_atTop (0:ℕ),he,h₁,h₂,ha,hr] with n hn hc hg hh hl hu
  have : NeZero n := ⟨hn.ne'⟩
  let r := oldDensity n (s (n+1))
  have hx := hl (s (n+1)) ⟨hg.1,hg.2.le⟩
  have hy := M.witness_bound (n := n) ht.le f hB hb r hm hc
    (hu r ⟨hh.1,hh.2.le⟩ (M.channel r))
  rw [← M.mean_residual_sq ht.le f (s (n+1)) hm 0]
  have hh' : B*(δ+δ) = ε/2 := by unfold δ; field_simp; ring
  rw [hh'] at hy
  exact (sub_le_iff_le_add.mp (abs_le.mp hx).2).trans ((add_le_add le_rfl hy).trans_eq (add_halves _))

end SBM
end Visibility

module
public import Visibility.PinTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Grow GraphKL Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {n m : ℕ} [NeZero n]
  (M : SBM L) {t b d ε : ℝ}

theorem sample_eval (t : ℝ) (m : ℕ) (f : Law L → ℝ) :
    M.sampleEval t m n f =
      sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel t) m (fun Q => f (emp Q)) := by
  rw [sampleEval,dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]
  rfl

theorem potential_eval (t : ℝ) (m : ℕ) :
    M.sampleEval t m n (M.potential t) =
      M.sampleEval t m n (M.psi t) - t * M.pinnedH t m n := by
  unfold potential
  rw [sample_sub,sample_scale,sample_H,pinH_eq]

theorem pin_increment (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hm : 0 < m)
    (he : let s := oldDensity n t
          sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m
            (fun Q => |M.birthKL s Q - M.psi s (emp Q)|) ≤ ε) :
    let s := oldDensity n t
    M.pinCost t m (n+1) - M.pinCost t m n ≤
      M.sampleEval s m n (M.potential s) + ε + s*slopeCost (L := L) d b t m n +
      m*(Fintype.card L:ℝ)/(n+1) := by
  intro s
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h := M.pin_tangent hd sm hw hm (old_pos ht hn) (old_lt ht n)
  rw [old_gap] at h
  change s*(M.pinnedH s m n - _) ≤ M.pinCost t m n - M.pinCost s m n at h
  have sm' : Small (t/((n+1:ℕ):ℝ)) b := by
    rw [← old_rate hn]
    exact sm.reduce (div_pos (old_pos ht hn) hn)
      (div_le_div_of_nonneg_right (old_lt ht n).le hn.le)
  have ha := (abs_le.mp (M.pinCost_chain sm' (fun a i => (hw a i).2) hm (n := n))).2
  have hh : sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m (M.birthKL s) -
      M.sampleEval s m n (M.psi s) ≤ ε := by
    have hl := sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m
      (F := fun Q => M.birthKL s Q - M.psi s (emp Q))
      (G := fun Q => |M.birthKL s Q - M.psi s (emp Q)|) (fun Q => le_abs_self _)
    rw [sample_eval]
    simp only [sample,condition,pins_sub,expect_sub] at hl ⊢
    exact hl.trans he
  rw [potential_eval]
  unfold s at *
  linarith

/-- The one-sided cavity inequality for the actual pinned graph costs. -/
theorem cavity_step (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      let s := oldDensity n t
      M.pinCost t m (n+1) - M.pinCost t m n ≤ M.sampleEval s m n (M.potential s) + ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have h₃ : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),M.birth_kl_limit ht h₃,
    slope_small (L := L) ht hd hb (div_pos h₃ ht)] with m hm he hh
  have hp := (tendsto_natCast_atTop_atTop.const_div_atTop (m*(Fintype.card L:ℝ))).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [he,hh,hp.eventually_lt_const h₃] with n hn h hs
  intro inst s
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs' := old_pos ht hn'
  obtain ⟨sm,hb'⟩ := h t ht le_rfl
  have hl := hn s ⟨hs',(old_lt ht n).le⟩ (M.channel s)
  apply (M.pin_increment ht hd sm hw hm hl).trans
  have ha : s*slopeCost (L := L) d b t m n ≤ ε/3 := by
    apply (mul_le_mul_of_nonneg_left hb' hs'.le).trans
    apply (mul_le_mul_of_nonneg_right (old_lt ht n).le (div_pos h₃ ht).le).trans_eq
    exact mul_div_cancel₀ _ ht.ne'
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one] at hs
  unfold s at *
  linarith

end SBM
end Visibility

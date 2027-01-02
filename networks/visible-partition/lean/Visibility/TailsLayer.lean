module
public import Visibility.TailsConvex
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! What one more layer adds to the relative entropy of the data, in terms of the
best steady laws without and with the layer. -/

set_option linter.unusedSectionVars false

namespace Side
open MarkFlow Tails Pin
universe u v
variable {L : Type u} [Fintype L] {Y Z : Type*} [Fintype Y] [Fintype Z]
  (W : Side L Y) (M : SBM L) {t : ℝ}

theorem Iso.price_eq {V : Side L Z} (e : W.Iso V) {n : ℕ} (Q : FiniteLaw (Labels n L)) :
    W.graphPrice M t Q = V.graphPrice M t Q := by
  rw [graphPrice,graphPrice,(e.column n).info_eq,(e.column n).condition_eq]

variable [DecidableEq L]

/-- The relative entropy per vertex tends to the largest potential, for outputs in
any universe. -/
theorem peak_tends (ht : 0 < t) :
    Tendsto (fun n : ℕ => W.graphPrice M t (M.iid n)/n) atTop (𝓝 (W.peak M ht.le)) := by
  let e := numbered_iso W
  rw [e.peak_eq]
  refine ((numbered W).peak_limit M ht).congr fun n => ?_
  unfold observedKL
  rw [e.price_eq]

/-- What a layer adds per vertex tends to the difference of the largest potentials. -/
theorem extra_tends (V : Side L Z) (ht : 0 < t) :
    Tendsto (fun n : ℕ => W.extra V M t n/n) atTop
      (𝓝 ((W.append V).peak M ht.le-W.peak M ht.le)) := by
  refine (((W.append V).peak_tends M ht).sub (W.peak_tends M ht)).congr fun n => ?_
  exact (sub_div _ _ _).symm

/-- A layer adds at most its mean information after it has been seen. -/
theorem extra_upper (V : Side L Z) {n : ℕ} [NeZero n] {b : ℝ} (sm : Astra.Binary.Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) : W.extra V M t n ≤
      n*(W.append V).fullEval M (n := n) t (fun P => V.average (SBM.emp P)) := by
  have he : W.extra V M t n =
      condition (W.data M sm hu).kernel (V.column n).info (M.iid n) := by
    rw [extra,(W.append V).data_price M sm hu,W.data_price M sm hu,
      ← (W.layer M V sm hu).info_eq,append_info,add_sub_cancel_left]
  rw [he,(W.append V).data_graph M sm hu,← (W.layer M V sm hu).condition_eq,append_condition]
  refine (expect_mono _ fun y => V.column_upper _).trans_eq ?_
  exact expect_mul_left _ _ _

end Side

namespace SBM
open MarkFlow Tails Pin
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

theorem layer_gain (M : SBM L) : LayerGain.{u,v} M := by
  intro t ht Y Z _ _ W H c v hv
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn
  constructor
  · intro h
    obtain ⟨b₀,hb₀⟩ := W.best_exists M ht.le
    have h₁ := W.peak_gain (gate H hv) hb₀
    rw [gate_average] at h₁
    have h₂ : c*v < (W.append (gate H hv)).peak M ht.le-W.peak M ht.le := by
      have := mul_lt_mul_of_pos_left (h b₀ hb₀) hv.1
      linarith
    obtain ⟨_,b,_,hb,hw⟩ := M.two_sided_bound
    filter_upwards [(W.extra_tends M (gate H hv) ht).eventually_const_lt h₂,
      small_eventually ht hb] with n hn hs _
    have h₃ : c*v*n ≤ W.extra (gate H hv) M t n := ((lt_div_iff₀ hs.1).mp hn).le
    refine ⟨h₃,?_⟩
    have h₄ := h₃.trans (W.extra_upper M (gate H hv) hs.2 fun a i => (hw a i).2)
    have h₅ : (W.append (gate H hv)).fullEval M (n := n) t
        (fun P => (gate H hv).average (emp P)) =
        v*(W.append (gate H hv)).fullEval M (n := n) t (fun P => H.average (emp P)) := by
      unfold Side.fullEval condition
      simp only [gate_average,expect_mul_left]
    rw [h₅] at h₄
    have h₆ : 0 < (n:ℝ)*v := mul_pos hs.1 hv.1
    refine le_of_mul_le_mul_left ?_ h₆
    linarith
  · intro h
    obtain ⟨b₀,hb₀⟩ := (W.append (gate H hv)).best_exists M ht.le
    have h₁ := W.peak_loss (gate H hv) hb₀
    rw [gate_average] at h₁
    have h₂ : (W.append (gate H hv)).peak M ht.le-W.peak M ht.le < c*v := by
      have := mul_lt_mul_of_pos_left (h b₀ hb₀) hv.1
      linarith
    filter_upwards [(W.extra_tends M (gate H hv) ht).eventually_lt_const h₂,hp] with n hn hn₀ _
    exact ((div_lt_iff₀ hn₀).mp hn).le

end SBM
end Visibility

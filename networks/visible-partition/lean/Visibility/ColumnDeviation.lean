module
public import Visibility.Innovation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary Real
variable {L Y Z : Type*} [Fintype L] [Fintype Y] [Fintype Z] [DecidableEq L]
    (W : Side L Y) (V : Side L Z) (M : SBM L) {t b d T ε : ℝ} {m n : ℕ} [NeZero n]

def columnDev (t : ℝ) (m n : ℕ) [NeZero n] :=
  W.observe M t m (fun Q => |(V.column n).info Q -
    n * ((W.append V).density M t m n - W.density M t m n)|)

theorem price_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (m : ℕ) :
    n * W.density M t m n =
      (W.data M sm hu).pinned (M.iid n) (uniform (Fin n)) (SBM.labelsAt n) m := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [density,mul_div_cancel₀ _ hn.ne',W.graphPrice_eq M sm hu]
  rfl

theorem column_deviation (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) :
    let A := W.data M sm hu
    let B := (W.append V).data M sm hu
    W.columnDev V M t m n ≤ B.dispersion (M.iid n) + A.dispersion (M.iid n) +
      2*(2*m*Fintype.card L+2) := by
  intro A B
  let P := M.iid n
  let p := uniform (Fin n)
  let U := SBM.labelsAt (L := L) n
  have h := A.pinned_increment (V.column n) P p U m
  have he : (A.append (V.column n)).Iso B := W.swap_column V (M.network sm hu)
  rw [he.pinned_eq,he.spread_eq] at h
  rw [columnDev,W.observe_eq M sm hu,mul_sub,(W.append V).price_eq M sm hu,
    W.price_eq M sm hu]
  apply h.trans
  apply (add_le_add (B.spread_bound P p U hm) (A.spread_bound P p U hm)).trans_eq
  unfold P
  ring

theorem column_concentration (hT : 0 < T) (hd : 0 < d) (hd' : d ≤ 1) (hb : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T, W.columnDev V M t m n ≤ n*ε := by
  obtain ⟨a,_,ha⟩ := W.data_concentration M hT hd hd' hb hw
  obtain ⟨c,_,hc⟩ := (W.append V).data_concentration M hT hd hd' hb hw
  have h := (step_zero (c+a)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (2*(2*(m:ℝ)*Fintype.card L+2)))
  rw [zero_add] at h
  filter_upwards [SBM.small_eventually hT hb,h.eventually_lt_const hε] with n hn he
  intro inst t ht
  have sm := hn.2.reduce (div_pos ht.1 hn.1) (div_le_div_of_nonneg_right ht.2 hn.1.le)
  apply (W.column_deviation V M sm (fun a i => (hw a i).2) hm).trans
  apply (add_le_add (add_le_add (hc n hn.1 t ht.1 ht.2 sm)
    (ha n hn.1 t ht.1 ht.2 sm)) le_rfl).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he.le hn.1.le)
  have hn' := hn.1
  unfold rootStep
  rw [mul_add (n:ℝ),mul_div_cancel₀ _ hn'.ne']
  apply le_of_eq
  have hp := sqrt_pos.mpr hn'
  have he' : (n:ℝ) * ((c+a)/√n) = √n*(c+a) := by
    rw [← mul_div_assoc,div_eq_iff hp.ne']
    rw [mul_right_comm (√n),← sq,sq_sqrt hn'.le]
  rw [he']
  ring

end Side
end Visibility

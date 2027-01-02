module

public import Astra.CurveCompare

@[expose] public section
noncomputable section
namespace Astra.Curve
open Filter Topology
variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L]
    {b c d : ℝ}

theorem phase (hq : 5 ≤ Fintype.card L) (hb : 0 < b) (hc : 0 < c) :
    let S := signal L b c
    (S.threshold < b+c ↔ boundary L b < b+qreal L*c) ∧
    (S.threshold ≤ b+c ↔ boundary L b ≤ b+qreal L*c) ∧
    (S.threshold = b+c ↔ boundary L b = b+qreal L*c) := by
  let S := signal L b c
  have he : S.r*(b+c) = c := by
    unfold S
    rw [signal_eq L hb hc,div_mul_cancel₀ _ (by positivity)]
  have h₁ : S.threshold < b+c ↔ boundary L b < b+qreal L*c := by
    rw [← mul_lt_mul_iff_right₀ S.hr.1,he]
    exact (strict_iff L hq hb hc).trans
      ((mul_lt_mul_iff_right₀ (qpos L)).symm.trans (add_lt_add_iff_left b).symm)
  have h₂ : S.threshold ≤ b+c ↔ boundary L b ≤ b+qreal L*c := by
    rw [← mul_le_mul_iff_right₀ S.hr.1,he]
    exact (weak_iff L hq hb hc).trans
      ((mul_le_mul_iff_right₀ (qpos L)).symm.trans (add_le_add_iff_left b).symm)
  refine ⟨h₁,h₂,?_⟩
  change S.threshold = _ ↔ _
  rw [le_iff_eq_or_lt] at h₂
  exact ⟨fun heq => le_antisymm (h₂.mp (Or.inl heq)) (not_lt.mp (fun h =>
    heq.not_lt (h₁.mpr h))),fun heq => (h₂.mpr heq.le).resolve_right (fun h =>
      heq.not_lt (h₁.mp h))⟩

end Astra.Curve

namespace Astra.Rates

private theorem sym_eq_of_r {L : Type} [Fintype L] {S T : Sym L} (h : S.r = T.r) : S = T := by
  cases S
  cases T
  simp only at h
  congr

variable (q : ℕ) [NeZero q] [Nontrivial (Fin q)] (r : Rates)

theorem threshold_coordinates (hq : 5 ≤ q) :
    let S := r.sym q (by omega)
    let A := Curve.boundary (Fin q) r.b
    (S.threshold < r.degree q ↔ A < r.a) ∧
    (S.threshold ≤ r.degree q ↔ A ≤ r.a) ∧
    (S.threshold = r.degree q ↔ A = r.a) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  let c := r.degree q*r.lam q
  have hc := mul_pos (r.degree_pos q hp) (r.lam_mem q hp).1
  have hd : r.b+c = r.degree q := by unfold c;linarith only [r.diff q hp]
  have ha : r.b+qreal (Fin q)*c = r.a := by
    unfold c qreal
    rw [Fintype.card_fin]
    linarith only [r.diff q hp,r.same q hp]
  have he : Curve.signal (Fin q) r.b c = r.sym q hp := by
    have hh : (Curve.signal (Fin q) r.b c).r = (r.sym q hp).r := by
      rw [Curve.signal_eq _ r.bpos hc,hd]
      exact mul_div_cancel_left₀ _ (r.degree_pos q hp).ne'
    exact sym_eq_of_r hh
  have hi := Curve.phase (Fin q) hr r.bpos (show 0 < c from hc)
  simp only [he,ha,hd] at hi
  exact hi

theorem rates_criterion (hq : 5 ≤ q) :
    let S := r.sym q (by omega)
    let A := Curve.boundary (Fin q) r.b
    (S.High (r.degree q) ↔ A < r.a) ∧ (S.Mean (r.degree q) ↔ A ≤ r.a) ∧
    (0 < S.F (r.degree q) ↔ A < r.a) ∧ (S.threshold = r.degree q ↔ A = r.a) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  have hi := (r.sym q hp).recovery hr _ (r.degree_pos q hp)
  obtain ⟨h₁,h₂,h₃⟩ := r.threshold_coordinates q hq
  exact ⟨hi.2.1.trans h₁,hi.2.2.1.trans h₂,hi.1.symm.trans (hi.2.1.trans h₁),h₃⟩

end Astra.Rates

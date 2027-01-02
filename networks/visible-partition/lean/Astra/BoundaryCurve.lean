module

public import Astra.CurvePhase

@[expose] public section
noncomputable section
namespace Astra.Curve
open Filter Topology

variable (q : ℕ) [NeZero q] [Nontrivial (Fin q)] {b d : ℝ}

def positive (b : ℝ) := {a : ℝ | ∃ r : Rates, r.b = b ∧ r.a = a ∧
    0 < (r.sym q (Nat.pos_of_ne_zero (NeZero.ne q))).F (r.degree q)}

def aStar (b : ℝ) := sInf (positive q b)

theorem positive_set (hq : 5 ≤ q) (hb : 0 < b) :
    positive q b = Set.Ioi (boundary (Fin q) b) := by
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  ext a
  constructor
  · rintro ⟨r,rfl,rfl,h⟩
    exact (r.rates_criterion q hq).2.2.1.mp h
  intro ha
  have hl := (bounds (Fin q) hr hb).1
  let r : Rates := ⟨a,b,hb,(lt_add_of_pos_right b (qpos (Fin q))).trans
    (hl.trans_lt (show boundary (Fin q) b < a from ha))⟩
  exact ⟨r,rfl,rfl,(r.rates_criterion q hq).2.2.1.mpr ha⟩

theorem aStar_eq (hq : 5 ≤ q) (hb : 0 < b) :
    aStar q b = boundary (Fin q) b := by
  rw [aStar,positive_set q hq hb,csInf_Ioi]

theorem curve_law (hq : 5 ≤ q) (r : Rates) :
    let S := r.sym q (Nat.pos_of_ne_zero (NeZero.ne q))
    (S.High (r.degree q) ↔ aStar q r.b < r.a) ∧
    (S.Mean (r.degree q) ↔ aStar q r.b ≤ r.a) ∧
    (0 < S.F (r.degree q) ↔ aStar q r.b < r.a) ∧
    (S.threshold = r.degree q ↔ aStar q r.b = r.a) := by
  rw [aStar_eq q hq r.bpos]
  exact r.rates_criterion q hq

theorem curve_comparison (hq : 5 ≤ q) (hb : 0 < b) (hd : b < d) :
    aStar q b+(d-b) ≤ aStar q d ∧ aStar q d < (d/b)*aStar q b ∧
    aStar q d/d < aStar q b/b := by
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  rw [aStar_eq q hq hb,aStar_eq q hq (hb.trans hd)]
  have he := boundary_compare (Fin q) hr hb hd
  exact ⟨he.1,he.2,boundary_ratio (Fin q) hr hb hd⟩

theorem curve_bounds (hq : 5 ≤ q) (hb : 0 < b) :
    b+q ≤ aStar q b ∧ aStar q b < b+q/2*(1+Real.sqrt (1+4*b)) := by
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  rw [aStar_eq q hq hb]
  simpa only [qreal,Fintype.card_fin] using bounds (Fin q) hr hb

theorem curve_small (hq : 5 ≤ q) :
    Tendsto (aStar q) (𝓝[>] (0:ℝ)) (𝓝 (q:ℝ)) := by
  have hr : 5 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  have he := boundary_small (Fin q) hr
  simp only [qreal,Fintype.card_fin] at he
  exact he.congr' (eventually_mem_nhdsWithin.mono fun _ h => (aStar_eq q hq h).symm)

end Astra.Curve

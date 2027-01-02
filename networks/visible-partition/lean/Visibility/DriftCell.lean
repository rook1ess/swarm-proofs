module
public import Visibility.DriftPredict

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift
open Astra.Binary

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

variable {a b c d : ℝ} {w v h : X → I → ℝ} {u r : Y → I → ℝ}
    (m : FiniteLaw X) (l : FiniteLaw Y)

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem valid (hd : 0 < d) (hs : Small c b) (hw : ∀ x i, w x i ∈ Set.Icc d b) :
    ∀ x, Valid (w x) c := fun x i =>
  ⟨mul_pos hs.pos (hd.trans_le (hw x i).1),lt_of_le_of_lt (hs.bound (hw x i).2) (by norm_num)⟩

theorem correction_sq (hs : Small c b) (hw : ∀ x i, w x i ∈ Set.Ioc (0:ℝ) b)
    (hh : ∀ x i, |h x i| ≤ b) (g : Obs I) (i : I) :
    correction m w h c g i ^ 2 ≤
      2*((post m w c g).expect fun x => h x i)^2 + 8*c*b^4 := by
  apply odds_error hs
  rw [correction,← expect_sub]
  apply abs_expect_le
  intro x
  have hp := hs.pos
  have hb := hs.hpos
  have hn : 0 < 1-c*w x i := by linarith [hs.bound (hw x i).2]
  have he : (1-c)*h x i/(1-c*w x i) - h x i = c*h x i*(w x i-1)/(1-c*w x i) := by
    field_simp; ring
  rw [he,abs_div,abs_of_pos hn,abs_mul,abs_mul,abs_of_pos hp,div_le_iff₀ hn]
  have hx : |w x i-1| ≤ b := abs_le.mpr ⟨by linarith [(hw x i).1,hs.top],by linarith [(hw x i).2]⟩
  calc
    _ ≤ c*b*b := by gcongr;exact hh x i
    _ = 2*c*b^2 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hs.bound (hw x i).2]) (by positivity)

def factor (a d b : ℝ) := 2 * penalty a (d/2) (2*b)

theorem factor_pos (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) : 0 < factor a d b :=
  mul_pos two_pos (penalty_pos ha (half_pos hd) (by positivity))

theorem cell_bound (hd : 0 < d) (hs : Small c b) (ha : 0 < a)
    (hw : ∀ x i, w x i ∈ Set.Icc d b) (hu : ∀ y i, u y i ∈ Set.Icc d b)
    (hh : ∀ x i, |h x i| ≤ b) (hv : ∀ x i, v x i = -a*w x i+h x i)
    (hr : ∀ y i, r y i = -a*u y i) (g : Obs I) (i : I) :
    cell (mass m w c) (mass l u c) (flux m w v c) (flux l u r c) g i ≤
    mass m w c g * (c * factor a d b) *
      (2*((post m w c g).expect fun x => h x i)^2 + 8*c*b^4) := by
  have hp := mass_pos m (valid hd hs hw) g
  have hc := hs.pos
  have hf := factor_pos ha hd hs.hpos
  cases hg : g i
  case true =>
    simp only [cell,hg,↓reduceIte]
    positivity
  have hn := sub_pos.mpr hs.domain.2
  have hl := div_pos hc hn
  have hz : c/(1-c) ≤ 2*c := (div_le_iff₀ hn).mpr (by nlinarith [hs.half])
  have hP : predict m w c g i ∈ Set.Icc (d/2) (2*b) :=
    GraphKL.odds_range _ hd hs (fun x => hw x i)
  have hQ : predict l u c g i ∈ Set.Icc (d/2) (2*b) :=
    GraphKL.odds_range _ hd hs (fun y => hu y i)
  rw [cell_split hg hp (mass_pos l (valid hd hs hu) g) hl
    ((half_pos hd).trans_le hP.1) ((half_pos hd).trans_le hQ.1)
    (mass_odds m hs.domain (valid hd hs hw) g i hg)
    (mass_odds l hs.domain (valid hd hs hu) g i hg)
    (flux_formula m hs.domain (valid hd hs hw) hv g i hg)
    (flux_pure l hs.domain (valid hd hs hu) hr g i hg)]
  apply (mul_le_mul_of_nonneg_left (absorb ha (half_pos hd) hP hQ _) (mul_pos hp hl).le).trans
  rw [← mul_assoc]
  apply mul_le_mul _ (correction_sq m hs (fun x j => ⟨hd.trans_le (hw x j).1,(hw x j).2⟩) hh g i)
    (sq_nonneg _) (by positivity)
  have he := penalty_pos ha (half_pos hd) (mul_pos two_pos hs.hpos)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hp.le) he.le).trans_eq ?_
  rw [factor]; ring

end Drift
end Visibility

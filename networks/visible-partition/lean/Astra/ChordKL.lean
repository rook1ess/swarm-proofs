module

public import Astra.ChordAxis

@[expose] public section
noncomputable section
namespace Astra
open Binary MeasureTheory

theorem sharp_square {z : ℝ} (hz : 0 < z) :
    (z-1)^2 ≤ 2*(z+1)*Λ z := by
  have hs := Real.sq_sqrt hz.le
  have he : z-1 = (Real.sqrt z-1)*(Real.sqrt z+1) := by nlinarith
  rw [he,mul_pow,mul_comm _ ((Real.sqrt z+1)^2)]
  apply mul_le_mul _ (Λ_sqrt hz) (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg (Real.sqrt z-1)]

def detError (a b c d : ℝ) :=
  remainder Λ Real.log a b - (Real.log (c/d)*a+(1-c/d)*b)

theorem det_identity {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    detError a b c d = b*c/d * Λ (a*d/(b*c)) := by
  simp only [detError,remainder,Λ,Real.log_div hc.ne' hd.ne',
    Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne',
    Real.log_mul ha.ne' hd.ne',Real.log_mul hb.ne' hc.ne']
  field_simp
  ring

theorem det_square {a b c d h : ℝ} (ha : a ∈ Set.Ioc 0 h) (hb : b ∈ Set.Ioc 0 h)
    (hc : c ∈ Set.Ioc 0 h) (hd : d ∈ Set.Ioc 0 h) :
    (a*d-b*c)^2 ≤ 4*h^3*detError a b c d := by
  have h₁ := ha.1
  have h₂ := hb.1
  have h₃ := hc.1
  have h₄ := hd.1
  have h₅ := h₁.trans_le ha.2
  let z := a*d/(b*c)
  have hz : 0 < z := by unfold z; positivity
  have hv : (a*d-b*c)^2 = (b*c)^2*(z-1)^2 := by
    rw [← mul_pow]
    unfold z
    rw [mul_sub,mul_div_cancel₀ _ (mul_pos h₂ h₃).ne',mul_one]
  have he : (b*c)^2*(2*(z+1)*Λ z) = (2*d*(a*d+b*c))*detError a b c d := by
    rw [det_identity h₁ h₂ h₃ h₄]
    unfold z
    field_simp
  rw [hv]
  apply (mul_le_mul_of_nonneg_left (sharp_square hz) (sq_nonneg _)).trans
  rw [he]
  apply mul_le_mul_of_nonneg_right
  · have hq := mul_le_mul ha.2 hd.2 h₄.le h₅.le
    have hr := mul_le_mul hb.2 hc.2 h₃.le h₅.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hd.2 (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add hq hr) (by positivity) (by positivity)).trans_eq (by ring)
  rw [det_identity h₁ h₂ h₃ h₄]
  exact mul_nonneg (by positivity) (Λ_nonneg hz)

namespace Sym
variable {L : Type} [Fintype L] (S : Sym L)

def crossDet (x y u v : Msg L) :=
  S.link y v*S.link x u-S.link x v*S.link y u

def crossRem (x y u v : Msg L) :=
  detError (S.link y v) (S.link x v) (S.link y u) (S.link x u)

theorem rem_chord (x y : Msg L) : HasChord (S.rem x y) (S.crossRem x y) := by
  refine ⟨(S.rem_supported x y).1,?_,?_⟩
  · intro u
    rw [crossRem,detError,kl_touch (S.link_pos _ _) (S.link_pos _ _),sub_self]
  intro u
  let r := S.link y u/S.link x u
  refine ⟨fun a => Real.log r*S.row a y+(1-r)*S.row a x,fun v => ?_⟩
  rw [linear_two,link_linear,link_linear,S.link_comm v y,S.link_comm v x]
  unfold rem crossRem detError r
  ring

theorem cross_lower [Nontrivial L] (x y u v : Msg L) :
    S.crossDet x y u v^2 ≤ 4*S.upper^3*S.crossRem x y u v :=
  det_square ⟨S.link_pos _ _,S.link_upper _ _⟩ ⟨S.link_pos _ _,S.link_upper _ _⟩
    ⟨S.link_pos _ _,S.link_upper _ _⟩ ⟨S.link_pos _ _,S.link_upper _ _⟩

end Sym
end Astra

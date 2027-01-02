module
public import Visibility.SpinAverage
public import Visibility.DegreeWick

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature

abbrev Duo := Spin × Spin

def signal (a : ℝ) (p q : Spin) := 1-a*sign p*sign q
def edgePair (a b : ℝ) (p q : Duo) := signal a p.1 q.1 * signal b p.2 q.2

def feature (a b : ℝ) (p : Duo) : Fin 4 → ℂ :=
  ![1,Complex.I*(Real.sqrt a:ℂ)*(sign p.1:ℂ),Complex.I*(Real.sqrt b:ℂ)*(sign p.2:ℂ),
    (Real.sqrt a:ℂ)*(Real.sqrt b:ℂ)*(sign p.1:ℂ)*(sign p.2:ℂ)]

variable {a b : ℝ}
theorem feature_pair (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Duo) :
    pairing (feature a b p) (feature a b q) = (edgePair a b p q:ℂ) := by
  have ha' : (Real.sqrt a:ℂ)^2 = a := by exact_mod_cast Real.sq_sqrt ha
  have hb' : (Real.sqrt b:ℂ)^2 = b := by exact_mod_cast Real.sq_sqrt hb
  simp [pairing,Fin.sum_univ_succ,feature,edgePair,signal]
  ring_nf
  simp only [Complex.I_sq,ha',hb']
  ring

theorem feature_form {J : Type*} (Z : J → ℝ) (r : Fin 4 → J) (a b : ℝ) (p : Duo) :
    form Z (feature a b p) r =
      spinForm (Z (r 0)) (Real.sqrt a*Z (r 1)) (Real.sqrt b*Z (r 2))
        (Real.sqrt a*Real.sqrt b*Z (r 3)) p := by
  simp [form,Fin.sum_univ_succ,feature,spinForm,plane]
  ring

theorem signal_symm (a : ℝ) (p q : Spin) : signal a p q = signal a q p := by
  unfold signal
  ring

theorem signal_pos (ha : a ∈ Set.Ico (0:ℝ) 1) (p q : Spin) : 0 < signal a p q := by
  have h : sign p*sign q ≤ 1 := by
    nlinarith [sign_small p,sign_small q,sq_nonneg (sign p-sign q)]
  exact sub_pos.mpr ((mul_assoc a _ _).trans_lt
    ((mul_le_of_le_one_right ha.1 h).trans_lt ha.2))

end Quadrature
end Visibility

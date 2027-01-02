module

public import Astra.CommuteRead

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter Topology

theorem pois_power (t b : ℝ) :
    HasSum (fun k => pois t k * b^k) (Real.exp (t*b-t)) := by
  have he (k) : pois t k * b^k = Real.exp (t*b-t) * pois (t*b) k := by
    unfold pois
    rw [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,show t*b-t + -(t*b) = -t by ring,mul_pow]
    ring
  simp_rw [he]
  simpa only [mul_one] using! (pois_total (t*b)).mul_left (Real.exp (t*b-t))

theorem pois_power_mean (t b : ℝ) :
    HasSum (fun k => pois t k * (k*b^k)) (Real.exp (t*b-t)*(t*b)) := by
  convert (pois_mean (t*b)).mul_left (Real.exp (t*b-t)) using 1
  funext k
  unfold pois
  rw [← mul_assoc (Real.exp (t*b-t)),← mul_assoc (Real.exp (t*b-t)),← Real.exp_add,
    show t*b-t + -(t*b) = -t by ring,mul_pow]
  ring

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {μ ν : Law L} {A r t : ℝ} {k : ℕ} {f : Msg L → ℝ}

def readValue (t : ℝ) (μ : Law L) : Evaluator L :=
  fun g => ∑' j, pois t j * ∫ u, S.norm u * g (S.root u) ∂draws μ j

theorem read_value (ht : 0 ≤ t) (hm : Centered μ) (hf : Continuous f) :
    S.readValue t μ f = ∫ u, f u ∂S.BP t μ :=
  (S.bp_int ht hm hf).symm

theorem read_sum (ht : 0 ≤ t) (μ : Law L) (g : C(Msg L,ℝ)) :
    HasSum (fun j => pois t j * S.response μ g j) (S.readValue t μ g) := by
  suffices h : Summable (fun j => pois t j * S.response μ g j) from h.hasSum
  apply Summable.of_norm_bounded ((pois_power t S.upper).summable.mul_right ‖g‖)
  intro k
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pois_nonneg ht _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht _)
  rw [response,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := S.upper^k*‖g‖)
    (Eventually.of_forall fun v => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [tested,norm_mul,Real.norm_eq_abs (S.norm v),abs_of_pos (S.norm_pos v)]
  exact mul_le_mul (S.norm_upper v) (g.norm_coe_le_norm _) (norm_nonneg _)
    ((S.norm_pos v).le.trans (S.norm_upper v))

theorem read_linear (ht : 0 ≤ t) (μ : Law L) : LinearEval (S.readValue t μ) := by
  intro f g hf hg a b
  let F : C(Msg L,ℝ) := ⟨f,hf⟩
  let G : C(Msg L,ℝ) := ⟨g,hg⟩
  apply (S.read_sum ht μ (a • F+b • G)).unique
  convert ((S.read_sum ht μ F).mul_left a).add ((S.read_sum ht μ G).mul_left b) using 1
  funext j
  rw [response_linear]
  ring

def readGap (t : ℝ) (μ ν : Law L) : Evaluator L := fun g =>
  S.readValue t μ g - S.readValue t ν g

variable [DecidableEq L]

theorem read_contract (ht : 0 ≤ t) (ha : 0 ≤ A) (hr : 1 < r)
    (hb : S.TestedBound (gapEval μ ν) A r) :
    S.TestedBound (S.readGap t μ ν) (Real.exp (t*S.upper-t)*(t*S.upper)*A)
      (S.share+(1-S.share)*r) := by
  intro y k f hf
  let g : C(Msg L,ℝ) := ⟨S.weightTest y f,S.weight_cont y hf.cont⟩
  let a := A*(S.share+(1-S.share)*r)^k
  have hs := S.share_range
  have hp : 0 ≤ a := mul_nonneg ha (pow_nonneg (add_nonneg hs.1.le
    (mul_nonneg (sub_nonneg.mpr hs.2.le) (zero_le_one.trans hr.le))) _)
  have hu (x : Msg L) : |S.transfer μ g x-S.transfer ν g x| ≤ S.upper*a :=
    (S.weighted_contract (linear_gap μ ν) hb hf x y).trans
      (mul_le_mul_of_nonneg_right (S.link_upper _ _) hp)
  have hd := (S.read_sum ht μ g).sub (S.read_sum ht ν g)
  simp only [← mul_sub] at hd
  have hi := (pois_power_mean t S.upper).mul_right a
  simp only [mul_assoc (pois t _)] at hi
  have he := pois_sandwich ht hd hi (S.response_change μ ν g hp hu)
  apply he.trans_eq
  unfold a; ring

end Sym
end Astra

module
public import Visibility.BranchTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)
  {j : ℕ} {μ ν : Law L} {F : (Fin k → L) → ℝ}

def pushRate (d b r : ℝ) := Mixer.contraction (d/b) r

theorem push_pos (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) : 0 < pushRate d b r := by
  have h := hd.trans_le hb
  have hv : 0 ≤ 1-d/b := sub_nonneg.mpr ((div_le_one h).mpr hb)
  unfold pushRate Mixer.contraction
  positivity

theorem push_less (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) : pushRate d b r < r :=
  Mixer.contraction_lt (div_pos hd (hd.trans_le hb)) hr

variable (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hg : Box d b g)
    (hf : ∀ x, |F x| ≤ 1)

include hb hr hw hg hf
theorem incoming_bound (ht : 0 ≤ t) (D : Dual L) (v : Children L j) :
    |D (incoming M W hd hb hw hg t v F)| ≤
      exp t*b^(j+1)*(radius D hd b r*pushRate d b r^k) := by
  have hp := radius_nonneg D hd hb hr
  have hc := push_pos hd hb hr
  have hb' := hd.trans_le hb
  rw [incoming,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (y : Y) :
      |D (branchPrice M W g t v y • branch M hd hb hw hg (W.message M t v y) F)| ≤
      branchPrice M W g t v y*(radius D hd b r*pushRate d b r^k) := by
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (price_nonneg M W hd hg _ _ _)]
    exact mul_le_mul_of_nonneg_left (branch_bound M hd hb hw hg hr D _ hf)
      (price_nonneg M W hd hg _ _ _)
  apply (Finset.sum_le_sum fun y _ => h y).trans
  rw [← Finset.sum_mul,pow_succ,← mul_assoc (exp t)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (price_total M W hg t v).trans
    (mul_le_mul_of_nonneg_right (M.mass_upper (fun a i => (hw a i).2) ht v) hb'.le)

def tested (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (j : ℕ) :=
  ∫ v, M.test t (W.kernelTest f) v ∂draws μ j

theorem star_compress (ht : 0 ≤ t) (μ ν : Law L) (j : ℕ) :
    |tested M W t (listTest hd g F) μ j-tested M W t (listTest hd g F) ν j| ≤
      (2:ℝ)^j*(exp t*b^j*(radius (gap μ ν) hd b r*pushRate d b r^k)) := by
  have hp := radius_nonneg (gap μ ν) hd hb hr
  have hc := push_pos hd hb hr
  have hb' := hd.trans_le hb
  cases j with
  | zero =>
    let f := M.test t (k := 0) (W.kernelTest (listTest hd g F))
    have h (σ : Law L) : tested M W t (listTest hd g F) σ 0 = f Fin.elim0 :=
      integral_eq_const (Eventually.of_forall fun x => congrArg f (Subsingleton.elim _ _))
    rw [h μ,h ν,sub_self,abs_zero];positivity
  | succ j =>
    have hi (i : Fin (j+1)) (v : Children L j) :
        |(∫ u, M.test t (W.kernelTest (listTest hd g F)) (insertChild i u v) ∂μ.toMeasure) -
          ∫ u, M.test t (W.kernelTest (listTest hd g F)) (insertChild i u v) ∂ν.toMeasure| ≤
        exp t*b^(j+1)*(radius (gap μ ν) hd b r*pushRate d b r^k) := by
      simp only [incoming_eval M W hd hb hw hg]
      exact incoming_bound M W hd hb hr hw hg hf ht (gap μ ν) v
    apply (replace_all μ ν (M.test_cont _ (W.kernelTest (listTest hd g F)).continuous) hi).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (@Nat.lt_two_pow_self (j+1)).le

end ReplicaMetric
end Visibility

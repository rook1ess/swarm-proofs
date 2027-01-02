module
public import Visibility.WeightPath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def position (a : L) : C(Msg L,ℝ) := ⟨fun u => u.val a,coord_cont a⟩

def factor (hd : 0 < d) (g : L → ℝ) (a : L) : C(Msg L,ℝ) :=
  (g a • position a) * reciprocal hd g

def score (hd : 0 < d) (g h : L → ℝ) : C(Msg L,ℝ) := price h * reciprocal hd g

def influence (hd : 0 < d) (g h : L → ℝ) (a : L) : C(Msg L,ℝ) :=
  (h a/g a) • (1 : C(Msg L,ℝ)) - score hd g h

theorem factor_apply (hd : 0 < d) (g : L → ℝ) (a : L) (u : Msg L) :
    factor hd g a u = ratio d g a u := (div_eq_mul_inv _ _).symm

theorem atom_product (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) :
    atom hd g x = price g * ∏ i, factor hd g (x i) := by
  ext u
  rw [ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  simp only [factor_apply]
  rfl

theorem factor_deriv (hd : 0 < d) (g h : L → ℝ) (s : ℝ) (hg : Box d b (line g h s))
    (a : L) : HasDerivAt (fun t => factor hd (line g h t) a)
      (factor hd (line g h s) a * influence hd (line g h s) h a) s := by
  have he : HasDerivAt (fun t => line g h t a) (h a) s := by
    simpa [line] using (((hasDerivAt_id' s).mul_const (h a)).const_add (g a))
  have hx := (he.smul_const (position a)).mul (reciprocal_deriv hd g h s hg)
  convert hx using 1
  · rfl
  have hp := hd.trans_le (hg a).1
  unfold factor influence score
  rw [mul_sub,mul_smul_comm,mul_one,← smul_mul_assoc,smul_smul,div_mul_cancel₀ _ hp.ne']
  ring

theorem product_deriv {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {s : ℝ} (U : Fin k → ℝ → A) (H : Fin k → A)
    (hU : ∀ i, HasDerivAt (U i) (U i s*H i) s) :
    HasDerivAt (fun x => ∏ i, U i x) ((∏ i, U i s) * ∑ j, H j) s := by
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hU i)
  convert hh using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul,← mul_assoc,Finset.prod_erase_mul _ _ hi]

end ReplicaMetric
end Visibility

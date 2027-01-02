module
public import Visibility.UniformPosterior
public import Visibility.SlotDegree

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

abbrev Dual (L : Type*) [Fintype L] := C(Msg L,ℝ) →L[ℝ] ℝ

def Box (d b : ℝ) (g : L → ℝ) := ∀ a, g a ∈ Set.Icc d b

theorem range_mean (hg : Box d b g) (u : Msg L) : linearTest g u ∈ Set.Icc d b := by
  constructor
  · calc
      d = ∑ a, d * u.val a := by rw [← Finset.mul_sum,u.property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i).1 (u.property.1 i)
  · calc
      _ ≤ ∑ a, b * u.val a :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i).2 (u.property.1 i)
      _ = _ := by rw [← Finset.mul_sum,u.property.2,mul_one]

def ratio (d : ℝ) (g : L → ℝ) (a : L) (u : Msg L) :=
  g a * u.val a / max (d/2) (linearTest g u)

theorem ratio_cont (hd : 0 < d) (g : L → ℝ) (a : L) : Continuous (ratio d g a) :=
  (continuous_const.mul (coord_cont a)).div (continuous_const.max (linear_cont g))
    (fun _ => (lt_of_lt_of_le (half_pos hd) (le_max_left _ _)).ne')

theorem ratio_eq (hd : 0 < d) (hg : Box d b g) (a : L) (u : Msg L) :
    ratio d g a u = g a * u.val a / linearTest g u := by
  rw [ratio,max_eq_right ((half_le_self hd.le).trans (range_mean hg u).1)]

theorem ratio_nonneg (hd : 0 < d) (hg : Box d b g) (a : L) (u : Msg L) :
    0 ≤ ratio d g a u := by
  rw [ratio_eq hd hg]
  exact div_nonneg (mul_nonneg (hd.le.trans (hg _).1) (u.property.1 _))
    (hd.le.trans (range_mean hg u).1)

theorem ratio_sum (hd : 0 < d) (hg : Box d b g) (u : Msg L) :
    ∑ a, ratio d g a u = 1 := by
  simp only [ratio_eq hd hg,← Finset.sum_div]
  exact div_self (hd.trans_le (range_mean hg u).1).ne'

def tilted (hd : 0 < d) (hg : Box d b g) (u : Msg L) : Msg L :=
  ⟨fun a => ratio d g a u,fun a => ratio_nonneg hd hg a u,ratio_sum hd hg u⟩

theorem ratio_weight (hd : 0 < d) (hg : Box d b g) (u : Msg L) (a : L) :
    linearTest g u * (tilted hd hg u).val a = g a * u.val a := by
  change linearTest g u * ratio d g a u = _
  rw [ratio_eq hd hg,mul_div_cancel₀ _ (hd.trans_le (range_mean hg u).1).ne']

def atom (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) : C(Msg L,ℝ) :=
  ⟨fun u => linearTest g u * ∏ i, ratio d g (x i) u,
    (linear_cont g).mul (continuous_finsetProd _ (fun i _ => ratio_cont hd g (x i)))⟩

def samples (u : Msg L) (k : ℕ) : FiniteLaw (Fin k → L) :=
  FiniteLaw.pi fun _ => ⟨u.val,u.property.1,u.property.2⟩

def listTest (hd : 0 < d) (g : L → ℝ) (F : (Fin k → L) → ℝ) : C(Msg L,ℝ) :=
  ∑ x, F x • atom hd g x

theorem listTest_eval (hd : 0 < d) (hg : Box d b g) (F : (Fin k → L) → ℝ) (u : Msg L) :
    listTest hd g F u = linearTest g u*(samples (tilted hd hg u) k).expect F := by
  simp only [listTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change F x * (linearTest g u * ∏ i, ratio d g (x i) u) =
    linearTest g u * ((∏ i, ratio d g (x i) u) * F x)
  ring

theorem listTest_norm (hd : 0 < d) (hb : 0 ≤ b) (hg : Box d b g) {F : (Fin k → L) → ℝ}
    (hf : ∀ x, |F x| ≤ 1) : ‖listTest hd g F‖ ≤ b := by
  apply ((listTest hd g F).norm_le hb).mpr
  intro u
  rw [Real.norm_eq_abs,listTest_eval hd hg,abs_mul,abs_of_pos (hd.trans_le (range_mean hg u).1)]
  exact (mul_le_of_le_one_right (hd.le.trans (range_mean hg u).1)
    (abs_expect_le _ hf)).trans (range_mean hg u).2

end ReplicaMetric
end Visibility

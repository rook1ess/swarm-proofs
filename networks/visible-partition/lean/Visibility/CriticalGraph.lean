module
public import Visibility.CriticalTail
public import Visibility.Posterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real (exp)
namespace Critical

variable {n : ℕ}

def base (n : ℕ) := toss (fun _ : Edge n => 4/(n:ℝ))

def likelihood (x : Bits n) (g : Graph n) :=
  ∏ e, coinRatio (4/n) (model.rate 4 x e) (g e)

theorem null_interior (hn : 8 ≤ (n : ℝ)) : 4/(n:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
  have hp : 0 < (n:ℝ) := by linarith
  exact ⟨by positivity,(div_lt_one hp).mpr (by linarith)⟩

theorem likelihood_eq (hn : 8 ≤ (n : ℝ)) (x : Bits n) (g : Graph n) :
    (model.channel 4 x).weight g = (base n).weight g * likelihood x g := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hv (e) : model.rate 4 x e ∈ Set.Icc (0:ℝ) 1 := by
    rw [Model.rate,actual]
    split <;> exact ⟨by positivity,(div_le_one hn').mpr (by linarith)⟩
  simp only [Model.channel,base,toss,likelihood,FiniteLaw.pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => coin_ratio (null_interior hn) (hv e) _

theorem rate_spin (x : Bits n) (e : Edge n) :
    model.rate 4 x e = (4+1*Real.sqrt 4*(sign (x e.val.1)*sign (x e.val.2)))/n := by
  have he : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  rw [Model.rate,he]
  simp only [model]
  ring

theorem lr_product (hn : 8 ≤ (n:ℝ)) (x y : Bits n) :
    let z := fun i => sign (x i)*sign (y i)
    (base n).expect (fun g => likelihood x g * likelihood y g) =
      ∏ e : Edge n, (1 + 1/(n-4:ℝ)*(z e.val.1*z e.val.2)) := by
  dsimp only
  simp only [base,toss,likelihood,← Finset.prod_mul_distrib]
  rw [expect_pi_product _ (fun e b => coinRatio (4/n) (model.rate 4 x e) b *
    coinRatio (4/n) (model.rate 4 y e) b)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [coin_cross (null_interior hn),rate_spin,rate_spin,
    edge_factor (by linarith : (0:ℝ) < n) (by norm_num : (0:ℝ)<4) (by linarith)]
  ring

theorem lr_bound (hn : 8 ≤ (n:ℝ)) (x y : Bits n) :
    (base n).expect (fun g => likelihood x g * likelihood y g) ≤
      exp 4 * exp (n*(R x y)^2/2) := by
  let z := fun i => sign (x i)*sign (y i)
  have hz (i) : |z i| = 1 := by simp [z,abs_mul]
  have hp : 0 < (n:ℝ)-4 := by linarith
  have hr : 0 < (n:ℝ) := by linarith
  have h0 (i j) : 0 ≤ 1 + 1/(n-4:ℝ)*(z i*z j) := by
    have ha : |1/(n-4:ℝ)*(z i*z j)| ≤ 1 := by
      rw [abs_mul,abs_mul,hz,hz,one_mul,mul_one,abs_of_pos (by positivity),
        div_le_one hp]
      linarith
    linarith [(abs_le.mp ha).1]
  rw [lr_product hn]
  apply (Finset.prod_le_prod₀ (fun e _ => h0 e.val.1 e.val.2)
    (fun e _ => (add_comm _ _).le.trans (Real.add_one_le_exp _))).trans
  rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp,← Finset.mul_sum]
  have he := quadratic_edge_sum z
  calc
    _ ≤ (∑ i, z i)^2/(2*(n-4:ℝ)) := by
      change 1/(n-4:ℝ) * (∑ e : Edge n, z e.val.1*z e.val.2) ≤ _
      field_simp
      linarith
    _ = (n:ℝ) * R x y ^ 2/2 + (2*n/(n-4:ℝ)) * R x y ^ 2 := by
      unfold R z
      field_simp
      ring
    _ ≤ _ := by
      have hs : R x y ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [R_le x y,abs_nonneg (R x y)]
      have hh : 2*n/(n-4:ℝ) ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
      linarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2*n/(n-4:ℝ)) hs]

def bad (ε : ℝ) (x y : Bits n) := hit (fun z => ε < |R x z|) y

theorem bad_small {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => replicas (model.iid n) (model.channel 4) (bad ε)) atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := tilt_cover hε
  have he := ((budget_zero T).const_mul (exp 4)).sqrt
  rw [mul_zero,Real.sqrt_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun n => expect_nonneg _ fun _ =>
      expect_nonneg _ fun _ => expect_nonneg _ fun _ => (hit_mem _ _).1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ))] with n hn
  have hu := truncated (model.iid n) (model.channel 4) (base n) likelihood
    (likelihood_eq hn) (f := bad ε) (fun _ _ => hit_mem _ _)
  apply (le_abs_self _).trans
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply hu.trans
  apply le_trans _ ((model.iid n).expect_const _).le
  apply expect_mono
  intro x
  have hx := mul_le_mul_of_nonneg_left (tail_mean hT (show (0:ℝ) < n by linarith) x)
    (Real.exp_pos 4).le
  apply le_trans _ hx
  rw [← expect_mul_left]
  apply expect_mono
  intro y
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (lr_bound hn x y) (hit_mem _ _).1

end Critical
end Visibility

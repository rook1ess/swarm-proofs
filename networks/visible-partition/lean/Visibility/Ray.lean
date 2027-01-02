module
public import Visibility.Model

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- Nearby distinct densities have a common integer sample size with local
distance between 1 and √2. The floor is used only to code countably many bins. -/
theorem common_size {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (h : s ≠ t)
    (hz : ⌊(N : ℝ)*s⌋ = ⌊(N : ℝ)*t⌋) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ (n : ℝ)*(s-t)^2 ∧ (n : ℝ)*(s-t)^2 ≤ 2 := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have ha := Int.lt_floor_add_one ((N : ℝ)*s)
  have hb := Int.floor_le ((N : ℝ)*s)
  rw [hz] at ha hb
  have hs : |(N : ℝ)*(s-t)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((N : ℝ)*t), Int.lt_floor_add_one ((N : ℝ)*t)]
  have hs2 : ((N : ℝ)*(s-t))^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((N : ℝ)*(s-t))]
  rw [mul_pow] at hs2
  have hN' : (N : ℝ)*(s-t)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (N : ℝ) ≤ (N : ℝ)^2)
      (sq_nonneg _)).trans hs2
  have hd : (s-t)^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (s-t))]
  have hd' : 0 < (s-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  let n := ⌈1 / (s-t)^2⌉₊
  have hlo : 1 / (s-t)^2 ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) < 1 / (s-t)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNn : (N : ℝ) ≤ n := ((le_div_iff₀ hd').mpr hN').trans hlo
  refine ⟨n, by exact_mod_cast hNn, (div_le_iff₀ hd').mp hlo, ?_⟩
  have hv := mul_lt_mul_of_pos_right hhi hd'
  rw [add_mul, div_mul_cancel₀ _ hd'.ne'] at hv
  linarith

/-- Failure at the larger experiment must be likely if the other law cannot
assign an arbitrarily small probability to the same event. -/
theorem two_point {Ω : Type*} [Fintype Ω] {P Q : FiniteLaw Ω}
    {B : ℝ} (hB : 0 < B) (hc : Controls P Q B)
    {A D : Ω → Prop} (hsep : ∀ x, ¬ D x → A x)
    (ha : prob P A < 1/(4*B)) (hd : prob Q D < 1/2) : False := by
  have hl := prob_mono Q hsep
  rw [prob_compl] at hl
  have hu : prob Q A ^ 2 ≤ B * prob P A := hc _ (hit_mem A)
  have he := (lt_div_iff₀ (by positivity : 0 < 4*B)).mp ha
  nlinarith [sq_nonneg (prob Q A - 1/2)]

abbrev ScalarEstimator := ∀ n : ℕ, Graph n → ℝ

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)

/-- The entire sequence of sample sizes is used. -/
def Fast (T : ScalarEstimator) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Vanishes (fun n => M.law n t)
    (fun n g => ε < Real.sqrt n * |T n g - t|)

private def Bin (T : ScalarEstimator) (b : ℝ) (N : ℕ) (z : ℤ) : Set ℝ :=
  {t | 0 < t ∧ 1 ≤ N ∧ ⌊(N : ℝ)*t⌋ = z ∧ ∀ n : ℕ, N ≤ n →
    2*t*b ≤ n ∧
    prob (M.law n t) (fun g => 1/3 < Real.sqrt n * |T n g - t|) <
      min (1/2) (1/(4 * Real.exp (2*2*b/t)))}

private theorem bin_unique (T : ScalarEstimator) {b : ℝ} (hb : 0 < b)
    (hu : ∀ a c, M.kernel a c ≤ b) (N : ℕ) (z : ℤ) :
    (M.Bin T b N z).Subsingleton := by
  rintro s ⟨hs,hN,hz,hs'⟩ t ⟨ht,_,hz',ht'⟩
  by_contra h
  obtain ⟨n,hn,hl,hr⟩ := common_size hN h (hz.trans hz'.symm)
  obtain ⟨hn1, ha⟩ := ht' n hn
  obtain ⟨hn2, hd⟩ := hs' n hn
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hc := M.graph_controls hnp ht hs.le hu hn1 (by nlinarith [mul_pos hs hb]) hr
  refine two_point (Real.exp_pos _) hc ?_ (lt_min_iff.mp ha).2 (lt_min_iff.mp hd).1
  intro g hD
  have hv : 1 ≤ Real.sqrt n * |s-t| := by
    rw [← Real.sqrt_sq_eq_abs (s-t), ← Real.sqrt_mul hnp.le]
    exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa)
  have hw := mul_le_mul_of_nonneg_left (abs_sub_le s (T n g) t) (Real.sqrt_nonneg (n : ℝ))
  rw [abs_sub_comm s (T n g), mul_add] at hw
  linarith [not_lt.mp hD]

/-- Countable superefficiency set on every fixed positive density ray.
No knowledge restriction on T other than using the same graph statistic for
every t is required. No variational formula or asymptotic KL estimate is used. -/
theorem countable_fast (T : ScalarEstimator) :
    {t | 0 < t ∧ M.Fast T t}.Countable := by
  obtain ⟨b,hb,hu⟩ := M.bound
  have hh : (⋃ N : ℕ, ⋃ z : ℤ, M.Bin T b N z).Countable :=
    Set.countable_iUnion fun N => Set.countable_iUnion fun z =>
      (M.bin_unique T hb hu N z).countable
  apply hh.mono
  rintro t ⟨ht,hf⟩
  have he := hf (1/3) (by norm_num)
  unfold Vanishes at he
  have hδ : (0 : ℝ) < min (1/2) (1/(4 * Real.exp (2*2*b/t))) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and
     ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*t*b))).and
       (he.eventually_lt_const hδ)))
  exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr
    ⟨⌊(N : ℝ)*t⌋, ht,(hN N le_rfl).1,rfl,fun n hn => (hN n hn).2⟩⟩

end SBM
end Visibility

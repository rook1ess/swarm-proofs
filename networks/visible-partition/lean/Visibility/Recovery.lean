module
public import Visibility.Contiguity
public import Visibility.Products

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- A real-valued score for every vertex, based solely on the observed graph. -/
abbrev Score (n : ℕ) := Graph n → Fin n → Set.Icc (-1 : ℝ) 1
abbrev Algorithm := ∀ n : ℕ, Score n
abbrev Sample (n : ℕ) (L : Type*) := Labels n L × Graph n

variable {L : Type*} {n : ℕ}

def signedSum (f : L → ℝ) (x : Score n) (z : Sample n L) : ℝ :=
  ∑ i, (x z.2 i).val * f (z.1 i)

def correlation (f : L → ℝ) (x : Score n) (z : Sample n L) := |signedSum f x z / n|

theorem score_le (x : Score n) (g : Graph n) (i : Fin n) : |(x g i).val| ≤ 1 :=
  abs_le.mpr (x g i).property

theorem corr_nonneg (f : L → ℝ) (x : Score n) (z : Sample n L) :
    0 ≤ correlation f x z := abs_nonneg _

theorem corr_bound {f : L → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B)
    (x : Score n) (z : Sample n L) : correlation f x z ≤ B := by
  by_cases hn : n = 0
  · subst n
    simpa [correlation]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [correlation,abs_div,abs_of_pos hn',div_le_iff₀ hn',signedSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Fin n, B)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (score_le _ _ _)).trans (hf _)
  · simp [mul_comm]

variable [Fintype L]

theorem bounded (f : L → ℝ) : ∃ B, 0 < B ∧ ∀ a, |f a| ≤ B := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun a => |f a|)).bddAbove
  exact ⟨max 1 x,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun a => (hx ⟨a,rfl⟩).trans (le_max_right _ _)⟩

namespace SBM
variable (M : SBM L) (t : ℝ) (f : L → ℝ)

def wins (ε : ℝ) (x : Score n) :=
  prob (M.joint n t) fun z => ε < correlation f x z

def gain (x : Score n) := (M.joint n t).expect (correlation f x)

def High : Prop := ∃ ε : ℝ, 0 < ε ∧ ∃ x : Algorithm,
  Tendsto (fun n => M.wins t f ε (x n)) atTop (𝓝 1)

def Mean : Prop := ∃ c : ℝ, 0 < c ∧ ∃ x : Algorithm, ∀ᶠ n in atTop, c ≤ M.gain t f (x n)

def Invisible : Prop := ∀ x : Algorithm, Tendsto (fun n => M.gain t f (x n)) atTop (𝓝 0)

/-- The event is strict as in the main statement. Finite outcomes suffice
for exact maximization over the continuum of bounded decision rules. -/
theorem best_exists (ε : ℝ) (n : ℕ) :
    ∃ x : Score n, ∀ y : Score n, M.wins t f ε y ≤ M.wins t f ε x := by
  classical
  let A := fun x : Score n => {z : Sample n L | ε < correlation f x z}
  let F := fun s : Set (Sample n L) => prob (M.joint n t) fun z => z ∈ s
  let z : Score n := fun _ _ => ⟨0,by simp⟩
  let S := (Set.range A).toFinset
  have hz : S.Nonempty := ⟨A z,by simp [S]⟩
  obtain ⟨s,hs,h⟩ := Finset.exists_max_image S F hz
  obtain ⟨x,rfl⟩ := Set.mem_toFinset.mp hs
  exact ⟨x,fun y => h (A y) (Set.mem_toFinset.mpr ⟨y,rfl⟩)⟩

def best (ε : ℝ) : Algorithm := fun n => (M.best_exists t f ε n).choose
def opt (ε : ℝ) (n : ℕ) := M.wins t f ε (M.best t f ε n)

theorem wins_le (ε : ℝ) (x : Score n) : M.wins t f ε x ≤ M.opt t f ε n :=
  (M.best_exists t f ε n).choose_spec x

theorem opt_le (ε : ℝ) (n : ℕ) : M.opt t f ε n ≤ 1 := prob_le _ _
theorem opt_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ M.opt t f ε n := prob_nonneg _ _

theorem high_iff : M.High t f ↔
    ∃ ε : ℝ, 0 < ε ∧ Tendsto (M.opt t f ε) atTop (𝓝 1) := by
  constructor
  · rintro ⟨ε,hε,x,hx⟩
    exact ⟨ε,hε,tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds
      (Eventually.of_forall fun n => M.wins_le t f ε (x n))
      (Eventually.of_forall (M.opt_le t f ε))⟩
  · rintro ⟨ε,hε,h⟩
    exact ⟨ε,hε,M.best t f ε,h⟩

theorem wins_gain (ε : ℝ) (x : Score n) : ε * M.wins t f ε x ≤ M.gain t f x := by
  rw [wins,prob,← expect_mul_left]
  apply expect_mono
  intro z
  unfold hit
  split
  · rename_i h
    simpa using h.le
  · rw [mul_zero]
    exact corr_nonneg _ _ _

theorem gain_wins {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B)
    (x : Score n) : M.gain t f x ≤ ε + B * M.wins t f ε x := by
  have h (z) : correlation f x z ≤ ε + B*hit (fun w => ε < correlation f x w) z := by
    unfold hit
    split
    · linarith [corr_bound hB hf x z]
    · rename_i h
      simpa using not_lt.mp h
  simpa only [gain,wins,prob,expect_add,expect_const,expect_mul_left] using (M.joint n t).expect_mono h

theorem High.mean (h : M.High t f) : M.Mean t f := by
  obtain ⟨ε,hε,x,hx⟩ := h
  refine ⟨ε/2,half_pos hε,x,?_⟩
  filter_upwards [hx.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn
  exact le_trans (by nlinarith) (M.wins_gain t f ε (x n))

theorem Invisible.not_mean (h : M.Invisible t f) : ¬ M.Mean t f := by
  rintro ⟨c,hc,x,hx⟩
  obtain ⟨n,hn,h'⟩ := (hx.and ((h x).eventually_lt_const hc)).exists
  exact h'.not_ge hn

theorem mean_iff : M.Mean t f ↔ ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ a →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ M.opt t f ε n := by
  constructor
  · rintro ⟨c,hc,x,hx⟩
    obtain ⟨B,hB,hf⟩ := bounded f
    refine ⟨c/2,half_pos hc,fun ε hε ha => ⟨(c/2)/B,by positivity,?_⟩⟩
    filter_upwards [hx] with n hn
    apply le_trans _ (M.wins_le t f ε (x n))
    rw [div_le_iff₀ hB]
    linarith [M.gain_wins t f hε.le hB.le hf (x n)]
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,hb,hh⟩ := h a ha le_rfl
    refine ⟨a*b,mul_pos ha hb,M.best t f a,?_⟩
    filter_upwards [hh] with n hn
    exact (mul_le_mul_of_nonneg_left hn ha.le).trans (M.wins_gain t f _ _)

end SBM
end Visibility

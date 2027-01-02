module
public import Visibility.SparseFixed
public import Visibility.DecisionWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin

theorem sparse_ratio (c : ℝ) :
    Tendsto (fun z => (z.1:ℝ)*c/z.2) sparseBudgets (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply budget_succ (P := fun m n : ℕ => dist ((m:ℝ)*c/n) 0 < ε)
  simpa only [Nat.cast_add,Nat.cast_one] using (Metric.tendsto_nhds.mp (ratio_zero c)) ε hε

def SparseWindow (a b : ℕ → ℕ → ℝ) (ε : ℝ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2;
    ∃ l r : ℕ, n ≤ 2*l ∧ l ≤ n ∧ r ≤ 3*n ∧ η*n ≤ (r:ℝ)-l ∧
      ∀ k : ℕ, l ≤ k → k < r → b m n ≤ a m k + ε

theorem SparseWindow.bound {a b D : ℕ → ℕ → ℝ} {ε : ℝ} (w : SparseWindow a b ε) (hε : 0 < ε)
    (hd : Tendsto (fun z => D z.1 z.2 / z.2) sparseBudgets (𝓝 0))
    (ha : ∀ᶠ z in sparseBudgets, a z.1 z.2 + (D z.1 (z.2+1) - D z.1 z.2) ≤ ε) :
    ∀ᶠ z in sparseBudgets, b z.1 z.2 ≤ 3*ε := by
  obtain ⟨η,hη,hw⟩ := w
  let δ := η*ε/4
  have hp : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ z in sparseBudgets, |D z.1 z.2| ≤ δ*z.2 := by
    filter_upwards [size_large.eventually (eventually_gt_atTop (0:ℕ)),
      (Metric.tendsto_nhds.mp hd) δ hp] with z hk he
    rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast] at he
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk)).mp he).le
  have hf := budget_range (P := fun m k => a m k + (D m (k+1) - D m k) ≤ ε ∧
    |D m k| ≤ δ*k) (ha.and he)
  filter_upwards [hw,hf,size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hn hK hn'
  rcases z with ⟨m,n⟩
  dsimp only at *
  obtain ⟨l,r,hl,hl',hr,hlen,h⟩ := hn
  have hlen' : 0 < (r:ℝ)-l := (mul_pos hη (Nat.cast_pos.mpr hn')).trans_le hlen
  have hlr : l < r := Nat.cast_lt (α := ℝ) |>.mp (sub_pos.mp hlen')
  have hsum (k : ℕ) (hk : l ≤ k) (hkr : k ≤ r) :
      D m k - D m l ≤ ((k:ℝ)-l)*(2*ε-b m n) := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),(hK j (by omega)).1,h j hj hkr]
  have hu := (abs_le.mp (hK l (by omega)).2).2
  have hv := (abs_le.mp (hK r (by omega)).2).1
  have hz : (r:ℝ)+l ≤ 4*n := by exact_mod_cast (by omega : r+l ≤ 4*n)
  have hm := mul_le_mul_of_nonneg_left hz hp.le
  have ht := mul_le_mul_of_nonneg_right hlen hε.le
  apply le_of_mul_le_mul_left _ hlen'
  unfold δ at hu hv hm
  linarith only [hu,hv,hm,ht,hsum r hlr.le le_rfl]

namespace SparseWindow
variable {a b : ℕ → ℕ → ℝ} {ε η : ℝ}

theorem forward (hη : 0 < η) (hhalf : η ≤ 1/2)
    (h : ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; ∀ k : ℕ, n ≤ k → (k:ℝ) - n ≤ η*n → b m n ≤ a m k + ε) :
    SparseWindow a b ε := by
  refine ⟨η,hη,?_⟩
  filter_upwards [h,size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hn hn'
  rcases z with ⟨m,n⟩
  dsimp only at *
  let d := ⌊η*n⌋₊
  have hd : (d:ℝ) ≤ η*n := Nat.floor_le (by positivity)
  have hd' : η*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have he : d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨n,n+d+1,by omega,le_rfl,by omega,?_,?_⟩
  · rw [Nat.cast_succ,Nat.cast_add]; linarith
  · intro k hnk hk
    apply hn k hnk
    have : (k:ℝ) ≤ n+d := by exact_mod_cast (by omega : k ≤ n+d)
    linarith

theorem backward (hη : 0 < η) (hhalf : η ≤ 1/2)
    (h : ∀ᶠ z in sparseBudgets, let m := z.1; let n := z.2; ∀ k : ℕ, k ≤ n → (n:ℝ) - k ≤ η*n → b m n ≤ a m k + ε) :
    SparseWindow a b ε := by
  refine ⟨η,hη,?_⟩
  filter_upwards [h,size_large.eventually (eventually_gt_atTop (0:ℕ))] with z hn hn'
  rcases z with ⟨m,n⟩
  dsimp only at *
  let d := ⌊η*n⌋₊
  have hd : (d:ℝ) ≤ η*n := Nat.floor_le (by positivity)
  have hd' : η*n < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have he : 2*d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) n)]
  have hsub := Nat.cast_sub (R := ℝ) (by omega : d ≤ n)
  refine ⟨n-d,n+1,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.cast_succ,hsub]; linarith
  · intro k hk hkn
    apply hn k (by omega)
    have : ((n-d:ℕ):ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith

end SparseWindow

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t : ℝ}

theorem sparse_convergence (ht : 0 < t) :
    Tendsto (fun z => M.pinnedCost t z.1 z.2 / z.2) sparseBudgets (𝓝 (M.F t)) := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have hl := (M.entropy_limit ht).comp size_large
  have hu := hl.add (sparse_ratio (Fintype.card L))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [budget_large.eventually (eventually_gt_atTop (0:ℕ)),
      size_large.eventually (small_eventually ht hb)] with z hm hn
    rcases z with ⟨m,n⟩
    simp only [Function.comp_apply] at *
    have : NeZero n := ⟨(Nat.cast_pos.mp hn.1).ne'⟩
    have h := M.pinCost_bound hd hn.2 hw hm
    rw [pinnedCost_eq]
  · rw [le_div_iff₀ hn.1,mul_comm]
    exact sub_nonneg.mp h.1
  · rw [div_le_iff₀ hn.1,add_mul,div_mul_cancel₀ _ hn.1.ne']
    linarith [h.2]

end SBM
end Visibility

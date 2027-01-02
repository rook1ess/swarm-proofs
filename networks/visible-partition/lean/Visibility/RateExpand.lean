module
public import Visibility.RatePath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Expansion of the entropy around one direction. The second-order part of the
paired expansion is a sum of squares, and everything of higher order is
controlled by the size of the deviations.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {d b r ρ : ℝ} {D : Dual L} {k : ℕ} {g h : L → ℝ}

theorem gain_series {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ => y^(n+2)/((n+1)*(n+2))) ((1-y)*log (1-y)+y) := by
  have h₀ := hasSum_pow_div_log_of_abs_lt_one hy
  have h₁ := (hasSum_nat_add_iff' 1).mpr h₀
  have h₂ := (h₀.mul_left y).sub h₁
  convert h₂ using 1
  · funext n
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hn' : ((n:ℝ)+2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one]
    ring

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def gainFn (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => (1-f x)*log (1-f x)+f x,
    (continuous_mul_log.comp (continuous_const.sub f.continuous)).add f.continuous⟩

theorem gain_sum {f : C(X,ℝ)} {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hf : ∀ x, |f x| ≤ c) :
    HasSum (fun n : ℕ => (1/(((n:ℝ)+1)*(n+2))) • f^(n+2)) (gainFn f) := by
  have hb (n : ℕ) : ‖(1/(((n:ℝ)+1)*(n+2))) • f^(n+2)‖ ≤ c^n := by
    apply (ContinuousMap.norm_le _ (pow_nonneg hc n)).mpr
    intro x
    rw [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 1/(((n:ℝ)+1)*(n+2)))]
    have h₁ : |f x|^(n+2) ≤ c^n := (pow_le_pow_left₀ (abs_nonneg _) (hf x) _).trans
      (pow_le_pow_of_le_one hc hc'.le (by omega))
    have h₂ : 1/(((n:ℝ)+1)*(n+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) n
      nlinarith
    exact (mul_le_of_le_one_left (by positivity) h₂).trans h₁
  have hs := Summable.of_norm_bounded (hasSum_geometric_of_lt_one hc hc').summable hb
  apply hs.hasSum_iff.mpr
  ext x
  rw [← ContinuousMap.tsum_apply hs]
  have he := gain_series ((hf x).trans_lt hc')
  change _ = (1-f x)*log (1-f x)+f x
  rw [← he.tsum_eq]
  apply tsum_congr
  intro n
  rw [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,one_div_mul_eq_div]
end

theorem first_term {F : ℕ → ℝ} {S C τ : ℝ} (hs : HasSum F S) (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hb : ∀ n, |F (n+1)| ≤ C*τ^n) : |S-F 0| ≤ C/(1-τ) := by
  have h := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one] at h
  have h' := h.norm_le_of_bounded ((hasSum_geometric_of_lt_one hτ hτ').mul_left C)
    (fun n => by rw [Real.norm_eq_abs];exact hb n)
  rwa [Real.norm_eq_abs] at h'

/-- Products of linear forms divided by powers of a positive linear form. -/
def formk (hd : 0 < d) (g : L → ℝ) (e : Fin k → L → ℝ) : C(Msg L,ℝ) :=
  price g*∏ i, score hd g (e i)

theorem formk_expand (hd : 0 < d) (hg : Box d b g) (e : Fin k → L → ℝ) :
    formk hd g e = ∑ x : Fin k → L, (∏ i, e i (x i)/g (x i)) • atom hd g x := by
  ext u
  have hs (i : Fin k) : score hd g (e i) u = ∑ a, (e i a/g a)*factor hd g a u := by
    rw [score_distribution hd hg,ContinuousMap.sum_apply]
    rfl
  rw [formk,ContinuousMap.mul_apply,ContinuousMap.prod_apply,ContinuousMap.sum_apply]
  simp only [hs]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,atom_product,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.prod_apply,smul_eq_mul]
  ring

def Near (ρ : ℝ) (g h : L → ℝ) := ∀ a, |h a| ≤ ρ*g a

theorem formk_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (hρ : 0 ≤ ρ)
    {e : Fin k → L → ℝ} (he : ∀ i, Near ρ g (e i)) :
    |D (formk hd g e)| ≤ (ρ*r)^k*radius D hd b r := by
  have hc (x : Fin k → L) : |∏ i, e i (x i)/g (x i)| ≤ ρ^k := by
    rw [Finset.abs_prod]
    have h (i : Fin k) : |e i (x i)/g (x i)| ≤ ρ := by
      have hp := hd.trans_le (hg (x i)).1
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact he i (x i)
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg _) (fun i _ => h i)
  rw [formk_expand hd hg,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h₁ : ∑ x : Fin k → L, |D ((∏ i, e i (x i)/g (x i)) • atom hd g x)| ≤
      ρ^k*sheet D hd g k := by
    rw [sheet,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (sheet_peak D hd hb hr hg k) (pow_nonneg hρ k)).trans_eq
  rw [mul_pow]
  ring

theorem formk_const (hd : 0 < d) (g h : L → ℝ) (k : ℕ) :
    formk hd g (fun _ : Fin k => h) = price g*score hd g h^k := by
  rw [formk,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem base_pos (hd : 0 < d) (hg : Box d b g) (u : Msg L) : 0 < linearTest g u :=
  hd.trans_le (range_mean hg u).1

theorem score_value (hd : 0 < d) (hg : Box d b g) (h : L → ℝ) (u : Msg L) :
    score hd g h u = linearTest h u/linearTest g u := by
  change linearTest h u*(max (d/2) (linearTest g u))⁻¹ = _
  rw [max_eq_right ((half_le_self hd.le).trans (range_mean hg u).1),div_eq_mul_inv]

theorem near_linear (hn : Near ρ g h) (u : Msg L) :
    |linearTest h u| ≤ ρ*linearTest g u := by
  unfold linearTest
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul,abs_of_nonneg (u.property.1 a),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn a) (u.property.1 a)

theorem score_small (hd : 0 < d) (hg : Box d b g) (hn : Near ρ g h) (u : Msg L) :
    |score hd g h u| ≤ ρ := by
  have hp := base_pos hd hg u
  rw [score_value hd hg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact near_linear hn u

def lam (y : L → ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => Λ (linearTest y u),
    ((continuous_mul_log.comp (linear_cont y)).sub (linear_cont y)).add continuous_const⟩

/-- The logarithm of the base form. It is positive, so no clipping is needed. -/
def logBase (g : L → ℝ) (hg : ∀ u : Msg L, 0 < linearTest g u) : C(Msg L,ℝ) :=
  ⟨fun u => log (linearTest g u),(linear_cont g).log fun u => (hg u).ne'⟩

theorem linear_add (g h : L → ℝ) (u : Msg L) :
    linearTest (g+h) u = linearTest g u+linearTest h u := by
  unfold linearTest
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => add_mul _ _ _

theorem linear_smul (c : ℝ) (g : L → ℝ) (u : Msg L) :
    linearTest (c • g) u = c*linearTest g u := by
  unfold linearTest
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

theorem split_entropy {Q x : ℝ} (hQ : 0 < Q) (hx : 0 < 1+x) :
    Λ (Q*(1+x)) = Q*(1+x)*log Q-Q+1+Q*((1+x)*log (1+x)-x) := by
  unfold Λ
  rw [log_mul hQ.ne' hx.ne']
  ring

theorem lam_near (hd : 0 < d) (hg : Box d b g) (hρ : ρ < 1) (hn : Near ρ g h) :
    lam (g+h) = lam g+price h*logBase g (base_pos hd hg)+
      price g*gainFn (-score hd g h) := by
  ext u
  have hp := base_pos hd hg u
  have hs := score_value hd hg h u
  have hx := (abs_le.mp (score_small hd hg hn u)).1
  have hx' : 0 < 1+score hd g h u := by linarith only [hx,hρ]
  have he : linearTest (g+h) u = linearTest g u*(1+score hd g h u) := by
    rw [linear_add,hs]
    field_simp
  have hh := split_entropy hp hx'
  have hm : linearTest g u*score hd g h u = linearTest h u := by
    rw [hs]
    field_simp
  change Λ (linearTest (g+h) u) = Λ (linearTest g u)+linearTest h u*log (linearTest g u)+
    linearTest g u*((1-(-score hd g h u))*log (1-(-score hd g h u))+-score hd g h u)
  rw [he,hh,sub_neg_eq_add,← hm]
  unfold Λ
  ring

def rest (hd : 0 < d) (g h : L → ℝ) : C(Msg L,ℝ) := price g*gainFn (-score hd g h)

def cubicTail (r ρ N : ℝ) := (ρ*r)^3*N/(1-ρ*r)

theorem rest_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (hρ : 0 ≤ ρ)
    (hs : ρ*r < 1) (hn : Near ρ g h) :
    |D (rest hd g h)-1/2*D (formk hd g (fun _ : Fin 2 => h))| ≤
      cubicTail r ρ (radius D hd b r) := by
  have hr' := zero_lt_one.trans_le hr
  have hρ' : ρ < 1 := (le_mul_of_one_le_right hρ hr).trans_lt hs
  have hN := radius_nonneg D hd hb hr
  have h₀ := gain_sum (f := -score hd g h) hρ hρ' (fun u => by
    rw [ContinuousMap.neg_apply,abs_neg]
    exact score_small hd hg hn u)
  have h₁ := (h₀.mul_left (price g)).map D D.continuous
  have h₂ := first_term (C := (ρ*r)^3*radius D hd b r) (τ := ρ*r) h₁ (by positivity) hs (by
    intro n
    have hb' := formk_bound (k := n+3) (D := D) hd hb hr hg hρ
      (fun _ : Fin (n+3) => hn)
    rw [formk_const] at hb'
    rw [Function.comp_apply,mul_smul_comm,map_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg (by positivity)]
    have he : |D (price g*(-score hd g h)^(n+1+2))| = |D (price g*score hd g h^(n+3))| := by
      rw [neg_pow,mul_left_comm]
      rcases neg_one_pow_eq_or C(Msg L,ℝ) (n+1+2) with h|h
      · rw [h,one_mul]
      · rw [h,neg_one_mul,map_neg,abs_neg]
    rw [he]
    have hc : 1/((((n+1:ℕ):ℝ)+1)*(((n+1:ℕ):ℝ)+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) n
      nlinarith
    apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hb'.trans_eq _)
    rw [pow_add]
    ring)
  rw [formk_const]
  have he : (D ∘ fun n : ℕ => price g*((1/(((n:ℝ)+1)*(n+2))) • (-score hd g h)^(n+2))) 0 =
      1/2*D (price g*score hd g h^2) := by
    rw [Function.comp_apply,mul_smul_comm,map_smul,smul_eq_mul]
    norm_num
  rw [he] at h₂
  exact h₂

end Rate
end Visibility

module

public import Astra.LocalPoisson
public import Astra.FreeField

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def cutoff (S : Sym L) (J : ℕ) (u : ℝ) (μ : Law L) :=
  ∑ i ∈ Finset.range (J+1), pois u i*S.site μ i

omit [DecidableEq L] in
theorem series_error {J : ℕ} [NeZero J] (S : Sym L) {μ : Law L} (hm : Centered μ) (ht : 0 ≤ t) :
    |S.ψ t μ-cutoff S J t μ| ≤ t^2*Real.log S.upper/J := by
  have hu := Real.log_nonneg S.upper_ge
  have hs := S.site_sum ht hm
  have hj : 0 < (J:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  let f := fun k => pois t k*S.site μ k
  let g := fun k : ℕ => pois t k*((k:ℝ)*(k-1))*Real.log S.upper
  have hx : HasSum g (t^2*Real.log S.upper) := (pois_fact_second t).mul_right _
  have hh : S.ψ t μ-cutoff S J t μ = ∑' i, f (i+(J+1)) := by
    rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add (J+1)]
    exact add_sub_cancel_left _ _
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (pois_nonneg ht _) (S.site_nonneg μ i)
  have hg (i : ℕ) : 0 ≤ g i := by
    cases i with
    | zero => simp [g]
    | succ k => simp only [g,Nat.cast_succ,add_sub_cancel_right]; exact
        mul_nonneg (mul_nonneg (pois_nonneg ht _) (by positivity)) hu
  have hle (i : ℕ) : f (i+(J+1))*J ≤ g (i+(J+1)) := by
    let a := i+(J+1)
    have hl : (J:ℝ) ≤ (a:ℝ)-1 := by unfold a;push_cast;linarith
    have hv := mul_le_mul (S.site_upper hm a) hl hj.le
      (mul_nonneg (Nat.cast_nonneg _) hu)
    unfold f g
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv (pois_nonneg ht a)).trans_eq (by unfold a;ring)
  rw [hh,abs_of_nonneg (tsum_nonneg fun _ => hf _),le_div_iff₀ hj,← tsum_mul_right]
  have ha : Summable (fun i => f (i+(J+1))) :=
    (summable_nat_add_iff (J+1)).mpr hs.summable
  have hb := (summable_nat_add_iff (J+1)).mpr hx.summable
  apply ((ha.mul_right (J:ℝ)).tsum_le_tsum hle hb).trans
  rw [← hx.tsum_eq,← hx.summable.sum_add_tsum_nat_add (J+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hg i)

def initial (S : Sym L) (J : ℕ) (A : Supply L) :=
  cutoff S J (1+0+A.mass) (input (standard A (le_refl 0)) blank.law).val

theorem initial_error {J : ℕ} [NeZero J] (S : Sym L) (A : Supply L) {T : ℝ} (h : A.mass ≤ T) :
    |S.free 0 A - initial S J A| ≤ (1+T)^2*Real.log S.upper/J := by
  have hh : 0 ≤ 1+0+A.mass := by linarith [A.nonneg]
  rw [S.free_start]
  apply (series_error (J := J) S (input (standard A (le_refl 0)) blank.law).property hh).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hh (by linarith) 2) (Real.log_nonneg S.upper_ge)) (Nat.cast_nonneg _)

end Astra.Scheme

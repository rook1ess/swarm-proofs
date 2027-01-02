module

public import Astra.WindowOrder

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Binary

variable {L : Type*} [Fintype L] [Nontrivial L] (S : Sym L)
  {n k m : ℕ} [NeZero n] {v d V D t T c ρ σ : ℝ}

def varScale (V D : ℝ) :=
  Real.sqrt (2*((V + (2*S.width)^2 + (D+2*S.width)^2) + (V+D^2)))

theorem err_scale (hk : k ≤ n) (hv : v ≤ n*V) (hd : d ≤ D) (hd0 : 0 ≤ d) :
    S.errTerm n k v d ≤ Real.sqrt n*S.varScale V D := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw := S.width_pos
  have he : k*(2*S.width/n) ≤ 2*S.width := by
    calc
      _ ≤ (n:ℝ)*(2*S.width/n) := by gcongr
      _ = _ := mul_div_cancel₀ _ hn.ne'
  rw [varScale,← Real.sqrt_mul hn.le,errTerm,extraVariance]
  apply Real.sqrt_le_sqrt
  rw [mul_left_comm (n:ℝ)]
  have h₁ : k*(2*S.width)^2 ≤ n*(2*S.width)^2 := by gcongr
  have h₂ : (d+k*(2*S.width/n))^2 ≤ (D+2*S.width)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add hd he) _
  have h₃ := pow_le_pow_left₀ hd0 hd 2
  nlinarith [mul_le_mul_of_nonneg_left h₂ hn.le,mul_le_mul_of_nonneg_left h₃ hn.le]

def smoothEnvelope (V D T c ε ρ σ : ℝ) (J n : ℕ) :=
  (T*fee S.lower S.upper + 2*S.upper^2)/n +
    Real.sqrt (S.corrCost * (4*S.upper^2 / (σ*n))) +
    (J/(2*c)*((S.varScale (V+T*S.upper*S.width^2) (D+S.graphShift T)/ρ)/Real.sqrt n +
      2*(2*ρ/σ*(4*S.upper^2))) + 2*c*S.upper^2 + ε)

theorem smooth_envelope (J : ℕ) (ε : ℝ) (hc : 0 < c) (hr : 0 < ρ) (hs : 0 < σ)
    (ht : 0 ≤ t) (hT : t ≤ T) (hv : v ≤ n*V) (hd : d ≤ D) (hd0 : 0 ≤ d)
    (hm : σ*n ≤ m) (hk : k ≤ n) (hk₁ : ρ*n ≤ k) (hk₂ : (k:ℝ) ≤ 2*ρ*n) :
    S.smoothedError n m k J v d t c ε ≤ S.smoothEnvelope V D T c ε ρ σ J n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hu := zero_lt_one.trans_le S.upper_ge
  have hw := S.width_pos
  have hfee := fee_pos S.lower_pos hu
  have hcc := S.corrCost_pos
  have he := S.err_scale hk (v := v+S.graphV n t) (d := d+S.graphShift t)
    (V := V + T*S.upper*S.width^2) (D := D + S.graphShift T)
    (by rw [mul_add]; unfold graphV; gcongr) (by unfold graphShift; gcongr)
    (by unfold graphShift; positivity)
  let A := S.varScale (V+T*S.upper*S.width^2) (D+S.graphShift T)
  have hpos : 0 ≤ A := Real.sqrt_nonneg _
  have hk' : (0:ℝ) < k := (mul_pos hr hn).trans_le hk₁
  have h₁ : S.errTerm n k (v+S.graphV n t) (d+S.graphShift t) / k ≤
      (A / ρ)/Real.sqrt n := by
    refine (div_le_div_of_nonneg_right he hk'.le).trans ?_
    change Real.sqrt n * A / k ≤ _
    calc
      _ ≤ Real.sqrt n * A / (ρ*n) := by gcongr
      _ = _ := by
        have hns := Real.sqrt_pos.mpr hn
        field_simp
        rw [Real.sq_sqrt hn.le,mul_comm]
  have h₂ : k*(4*S.upper^2)/m ≤ 2*ρ/σ*(4*S.upper^2) := by
    calc
      _ ≤ 2*ρ*n*(4*S.upper^2)/(σ*n) := by gcongr
      _ = _ := by field_simp
  unfold smoothedError smoothEnvelope
  gcongr

end Astra.Sym

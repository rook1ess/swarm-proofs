module
public import Visibility.TailsBelow
public import Visibility.TailsWhole

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Lower bounds for the information that a handful of marks gives about the label. -/

set_option linter.unusedSectionVars false

theorem pois_shift (t : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), (k:ℝ)*pois t k = t*∑ k ∈ Finset.range N, pois t k := by
  rw [Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => pois_next t k

/-- The chance of at least `N` marks. -/
theorem pois_tail {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    1-∑ k ∈ Finset.range N, pois t k ∈ Set.Icc 0 (t/N) := by
  have hp := pois_total t
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · have := hp.summable.sum_le_tsum (Finset.range N) fun k _ => pois_nonneg ht k
    rw [hp.tsum_eq] at this
    linarith
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have h₁ := (hasSum_nat_add_iff' (m+1)).mpr hp
    have h₂ := ((hasSum_nat_add_iff' m).mpr hp).mul_left (t/((m+1:ℕ):ℝ))
    have h₃ := hasSum_le (fun k => ?_) h₁ h₂
    · refine h₃.trans (mul_le_of_le_one_right (div_nonneg ht hN'.le) ?_)
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) => pois_nonneg ht k
      linarith
    · have h₄ := pois_next t (k+m)
      have h₅ : pois t (k+(m+1)) = t/((k+m+1:ℕ):ℝ)*pois t (k+m) := by
        rw [div_mul_eq_mul_div,← h₄,mul_div_cancel_left₀]
        · rfl
        · positivity
      rw [h₅]
      apply mul_le_mul_of_nonneg_right _ (pois_nonneg ht _)
      apply div_le_div_of_nonneg_left ht (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]

namespace Marks
open MeasureTheory Real
universe u v
variable {L : Type u} [Fintype L] {Z : Type v} [Fintype Z]

/-- The mean of a product with the sum of the logarithms of its factors. -/
theorem log_power (ν : FiniteLaw Z) (f : Z → ℝ) (k : ℕ) :
    ν.expect f*(FiniteLaw.pi fun _ : Fin k => ν).expect
      (fun z => (∏ i, f (z i))*∑ i, log (f (z i))) =
      k*(ν.expect fun z => f z*log (f z))*ν.expect f^k := by
  have hp (k : ℕ) : (FiniteLaw.pi fun _ : Fin k => ν).expect (fun z => ∏ i, f (z i)) =
      ν.expect f^k := by
    rw [expect_pi_product (fun _ : Fin k => ν) fun _ => f]
    simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [expect_cons]
    have h (z : Fin k → Z) : ν.expect (fun i =>
        (∏ l, f (Fin.cons (α := fun _ => Z) i z l))*
          ∑ l, log (f (Fin.cons (α := fun _ => Z) i z l))) =
        (ν.expect fun z => f z*log (f z))*(∏ l, f (z l))+
          ν.expect f*((∏ l, f (z l))*∑ l, log (f (z l))) := by
      simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [← expect_mul_right,← expect_mul_right,← expect_add]
      exact expect_congr _ fun i => by ring
    simp only [h]
    rw [expect_add,expect_mul_left,expect_mul_left,hp,ih]
    push_cast
    ring

variable (M : SBM L) (ν : FiniteLaw Z) (w : Z → Msg L) {τ : ℝ} {K : Finset ℕ}

/-- The logarithmic part of the information rate for one label. -/
def heat (a : L) : ℝ := ν.expect fun z => M.field a (w z)*log (M.field a (w z))

theorem gain_eq : gain M ν w =
    ∑ a, M.prior.weight a*(heat M ν w a-strength M ν w a+1) := by
  rw [gain,swap_expect]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  unfold Λ heat strength
  change ν.expect (fun z => M.field a (w z)*log (M.field a (w z))-M.field a (w z)+1) = _
  rw [expect_add,expect_sub,expect_const]

variable {ν w}

theorem chance_log (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (a : L) (o : Σ k : K, Fin k → Z) :
    log (((handful M w K hν hτ).kernel a).weight (some o)/
      (handful M w K hν hτ).base.weight (some o)) =
      -τ*(strength M ν w a-1)+∑ i, log (M.field a (w (o.2 i))) := by
  have h₁ : 0 < ∏ i, ν.weight (o.2 i) := Finset.prod_pos fun i _ => hν _
  have h₂ : 0 < ∏ i, M.field a (w (o.2 i)) := Finset.prod_pos fun i _ => M.field_pos _ _
  have h₃ : 0 < τ^(o.1:ℕ)/(o.1:ℕ).factorial := by positivity
  have h : ((handful M w K hν hτ).kernel a).weight (some o)/
      (handful M w K hν hτ).base.weight (some o) =
      exp (-τ*(strength M ν w a-1))*∏ i, M.field a (w (o.2 i)) := by
    change exp (-(τ*strength M ν w a))*(τ^(o.1:ℕ)/(o.1:ℕ).factorial)*
      (∏ i, ν.weight (o.2 i)*M.field a (w (o.2 i)))/
        (exp (-(τ*1))*(τ^(o.1:ℕ)/(o.1:ℕ).factorial)*∏ i, ν.weight (o.2 i)*1) = _
    rw [Finset.prod_mul_distrib]
    simp only [mul_one]
    rw [show -(τ*strength M ν w a) = -τ+-τ*(strength M ν w a-1) by ring,exp_add]
    field_simp
  rw [h,log_mul (exp_pos _).ne' h₂.ne',log_exp,
    log_prod (fun i _ => (M.field_pos a (w (o.2 i))).ne')]

/-- The information about one label, without the convexity loss of the blank outcome. -/
theorem handful_cost (hν : ∀ z, 0 < ν.weight z) (hτ : 0 < τ) (a : L) :
    -τ*(strength M ν w a-1)*(∑ k ∈ K, pois (τ*strength M ν w a) k)+
      heat M ν w a*((∑ k ∈ K, (k:ℝ)*pois (τ*strength M ν w a) k)/strength M ν w a)+
      (∑ k ∈ K, pois τ k-∑ k ∈ K, pois (τ*strength M ν w a) k) ≤
    Pin.KL ((handful M w K hν hτ).kernel a) (handful M w K hν hτ).base := by
  let S := strength M ν w a
  have hS : 0 < S := strength_pos M w hν a
  let W := handful M w K hν hτ
  rw [Pin.KL,expect,Fintype.sum_option,Fintype.sum_sigma]
  have h₁ : ∑ k ∈ K, pois τ k-∑ k ∈ K, pois (τ*S) k ≤
      (W.kernel a).weight none*log ((W.kernel a).weight none/W.base.weight none) := by
    have hx := W.positive a none
    have hy := W.full none
    have e₁ : (W.kernel a).weight none = 1-∑ k ∈ K, pois (τ*S) k := rfl
    have e₂ : W.base.weight none = 1-∑ k ∈ K, pois τ k := by
      change 1-∑ k ∈ K, pois (τ*1) k = _
      rw [mul_one]
    have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le
    rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at h
    refine Eq.trans_le ?_ h
    rw [e₁,e₂]
    ring
  have h₂ (k : K) : ∑ z : Fin k → Z, (W.kernel a).weight (some ⟨k,z⟩)*
      log ((W.kernel a).weight (some ⟨k,z⟩)/W.base.weight (some ⟨k,z⟩)) =
      -τ*(S-1)*pois (τ*S) k+heat M ν w a*((k:ℝ)*pois (τ*S) k/S) := by
    have e₁ : ∑ z : Fin k → Z, ∏ i, ν.weight (z i)*M.field a (w (z i)) = S^(k:ℕ) :=
      strength_power M ν w a k
    have e₂ := log_power ν (fun z => M.field a (w z)) k
    change S*_ = k*heat M ν w a*S^(k:ℕ) at e₂
    have e₃ : ∑ z : Fin k → Z, (∏ i, ν.weight (z i)*M.field a (w (z i)))*
        ∑ i, log (M.field a (w (z i))) = k*heat M ν w a*S^(k:ℕ)/S := by
      rw [eq_div_iff hS.ne',mul_comm,← e₂]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.prod_mul_distrib,mul_assoc]
      rfl
    have e₄ (z : Fin k → Z) : (W.kernel a).weight (some ⟨k,z⟩)*
        log ((W.kernel a).weight (some ⟨k,z⟩)/W.base.weight (some ⟨k,z⟩)) =
        exp (-(τ*S))*(τ^(k:ℕ)/(k:ℕ).factorial)*(-τ*(S-1)*
          (∏ i, ν.weight (z i)*M.field a (w (z i)))+
          (∏ i, ν.weight (z i)*M.field a (w (z i)))*∑ i, log (M.field a (w (z i)))) := by
      rw [chance_log M hν hτ a ⟨k,z⟩]
      change exp (-(τ*S))*(τ^(k:ℕ)/(k:ℕ).factorial)*
        (∏ i, ν.weight (z i)*M.field a (w (z i)))*(-τ*(S-1)+_) = _
      ring
    simp only [e₄,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [e₁,e₃,pois,mul_pow]
    ring
  change _ ≤ (W.kernel a).weight none*log ((W.kernel a).weight none/W.base.weight none)+
    ∑ k : K, ∑ z : Fin k → Z, (W.kernel a).weight (some ⟨k,z⟩)*
      log ((W.kernel a).weight (some ⟨k,z⟩)/W.base.weight (some ⟨k,z⟩))
  simp only [h₂]
  rw [Finset.sum_coe_sort K fun k => -τ*(S-1)*pois (τ*S) k+heat M ν w a*((k:ℝ)*pois (τ*S) k/S),
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_div]
  linarith

theorem field_le {b : ℝ} (hb : ∀ a c, M.kernel a c ≤ b) (a : L) (u : Msg L) : M.field a u ≤ b := by
  have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hb a c) (u.property.1 c)
  rw [← Finset.mul_sum,u.property.2,mul_one] at h
  exact h

theorem strength_le {b : ℝ} (hb : ∀ a c, M.kernel a c ≤ b) (a : L) : strength M ν w a ≤ b :=
  (expect_mono _ fun z => field_le M hb a (w z)).trans_eq (expect_const _ _)

theorem heat_le {b : ℝ} (hb₀ : 0 ≤ b) (hb : ∀ a c, M.kernel a c ≤ b) (a : L) :
    heat M ν w a ≤ b^2 := by
  refine (expect_mono _ fun z => ?_).trans_eq (expect_const _ _)
  have h₁ := M.field_pos a (w z)
  have h₂ := field_le M hb a (w z)
  have h₃ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₁) h₁.le
  nlinarith

theorem single_gain (M : SBM L) : SingleGain.{u,v} M := by
  obtain ⟨b,hb₀,hb⟩ := M.bound
  refine ⟨b^3+b^2+1,?_⟩
  intro Z _ ν w τ hν hτ _
  rw [Side.average_top,gain_eq,Finset.mul_sum]
  have h (a : L) : τ*(heat M ν w a-strength M ν w a+1)-(b^3+b^2+1)*τ^2 ≤
      Pin.KL ((handful M w {1} hν hτ).kernel a) (handful M w {1} hν hτ).base := by
    refine le_trans ?_ (handful_cost M hν hτ a)
    let S := strength M ν w a
    let X := heat M ν w a
    have hS : 0 < S := strength_pos M w hν a
    have hS' : S ≤ b := strength_le M hb a
    have hX : X ≤ b^2 := heat_le M hb₀.le hb a
    simp only [Finset.sum_singleton,Nat.cast_one,one_mul]
    have e₁ : pois (τ*S) 1 = τ*S*exp (-(τ*S)) := by unfold pois; simp; ring
    have e₂ : pois τ 1 = τ*exp (-τ) := by unfold pois; simp; ring
    have e₃ : pois (τ*S) 1/S = τ*exp (-(τ*S)) := by rw [e₁]; field_simp
    change _ ≤ -τ*(S-1)*pois (τ*S) 1+X*(pois (τ*S) 1/S)+(pois τ 1-pois (τ*S) 1)
    rw [e₃,e₁,e₂]
    have g₁ := add_one_le_exp (-(τ*S))
    have g₂ := add_one_le_exp (-τ)
    have g₃ : exp (-(τ*S)) ≤ 1 := exp_le_one_iff.mpr (by
      have := mul_pos hτ hS
      linarith)
    have g₄ := exp_pos (-(τ*S))
    obtain ⟨y,hy⟩ : ∃ y, y = exp (-(τ*S)) := ⟨_,rfl⟩
    rw [← hy] at g₁ g₃ g₄ ⊢
    have f₁ : X*(1-y) ≤ b^3*τ := by
      have p₁ : X*(1-y) ≤ b^2*(1-y) := mul_le_mul_of_nonneg_right hX (by linarith)
      have p₂ : b^2*(1-y) ≤ b^2*(τ*b) := mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hS' hτ.le]) (sq_nonneg b)
      linarith
    have f₂ : (S-1)*(S*y) ≤ b^2 := by
      have p₁ : (S-1)*(S*y) ≤ S*(S*y) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hS.le g₄.le)
      have p₂ : S*(S*y) ≤ S*S := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hS.le g₃) hS.le
      have p₃ : S*S ≤ b*b := mul_le_mul hS' hS' hS.le hb₀.le
      linarith
    have f₃ : S*y ≤ S := mul_le_of_le_one_right hS.le g₃
    have f₄ := mul_le_mul_of_nonneg_left f₁ hτ.le
    have f₅ := mul_le_mul_of_nonneg_left f₂ (sq_nonneg τ)
    have f₆ := mul_le_mul_of_nonneg_left f₃ hτ.le
    have f₇ := mul_le_mul_of_nonneg_left g₂ hτ.le
    change τ*(X-S+1)-_ ≤ _
    linarith
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h a) (M.full a).le
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.prior.total,one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem full_gain (M : SBM L) : FullGain.{u,v} M := by
  intro τ hτ ε hε
  obtain ⟨b₀,hb₀',hb'⟩ := M.bound
  let b := max b₀ 1
  have hb₁ : 1 ≤ b := le_max_right _ _
  have hb₀ : 0 < b := by linarith
  have hb (a c) : M.kernel a c ≤ b := (hb' a c).trans (le_max_left _ _)
  let R := (τ+τ*b^2+1)*(τ*b)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (R/ε)
  refine ⟨N₀+1,?_⟩
  intro N hN Z _ ν w hν
  have hNp : 0 < N := by omega
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hNp
  have herr : R/N ≤ ε := by
    rw [div_le_iff₀ hN']
    rw [div_lt_iff₀ hε] at hN₀
    have : (N₀:ℝ) ≤ N := by exact_mod_cast (Nat.le_succ N₀).trans hN
    nlinarith
  rw [Side.average_top,gain_eq,Finset.mul_sum]
  have h (a : L) : τ*(heat M ν w a-strength M ν w a+1)-ε ≤
      Pin.KL ((handful M w (Finset.range (N+1)) hν hτ).kernel a)
        (handful M w (Finset.range (N+1)) hν hτ).base := by
    refine le_trans ?_ (handful_cost M hν hτ a)
    let S := strength M ν w a
    let X := heat M ν w a
    have hS : 0 < S := strength_pos M w hν a
    have hS' : S ≤ b := strength_le M hb a
    have hX : X ≤ b^2 := heat_le M hb₀.le hb a
    have hτS : 0 ≤ τ*S := (mul_pos hτ hS).le
    have t₁ := pois_tail hτS hNp
    have t₂ := pois_tail hτS (Nat.succ_pos N)
    have t₃ := pois_tail hτ.le (Nat.succ_pos N)
    have small {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ τ*b) : x/((N+1:ℕ):ℝ) ≤ τ*b/N := by
      apply div_le_div₀ (by positivity) hx hN'
      push_cast
      linarith
    have s₁ : 1-∑ k ∈ Finset.range N, pois (τ*S) k ≤ τ*b/N := t₁.2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS' hτ.le) hN'.le)
    have s₂ := t₂.2.trans (small hτS (mul_le_mul_of_nonneg_left hS' hτ.le))
    have s₃ := t₃.2.trans (small hτ.le (le_mul_of_one_le_right hτ.le hb₁))
    have e₁ : (∑ k ∈ Finset.range (N+1), (k:ℝ)*pois (τ*S) k)/S =
        τ*∑ k ∈ Finset.range N, pois (τ*S) k := by
      rw [pois_shift]
      field_simp
    change _ ≤ -τ*(S-1)*(∑ k ∈ Finset.range (N+1), pois (τ*S) k)+
      X*((∑ k ∈ Finset.range (N+1), (k:ℝ)*pois (τ*S) k)/S)+
      (∑ k ∈ Finset.range (N+1), pois τ k-∑ k ∈ Finset.range (N+1), pois (τ*S) k)
    rw [e₁]
    obtain ⟨p,hp⟩ : ∃ p, p = ∑ k ∈ Finset.range N, pois (τ*S) k := ⟨_,rfl⟩
    obtain ⟨q,hq⟩ : ∃ q, q = ∑ k ∈ Finset.range (N+1), pois (τ*S) k := ⟨_,rfl⟩
    obtain ⟨o,ho⟩ : ∃ o, o = ∑ k ∈ Finset.range (N+1), pois τ k := ⟨_,rfl⟩
    have t₁' := t₁.1
    have t₂' := t₂.1
    have t₃' := t₃.1
    change 0 ≤ 1-∑ k ∈ Finset.range (N+1), pois (τ*S) k at t₂'
    change 0 ≤ 1-∑ k ∈ Finset.range (N+1), pois τ k at t₃'
    change 1-∑ k ∈ Finset.range (N+1), pois (τ*S) k ≤ _ at s₂
    change 1-∑ k ∈ Finset.range (N+1), pois τ k ≤ _ at s₃
    rw [← hp] at s₁ t₁' ⊢
    rw [← hq] at s₂ t₂' ⊢
    rw [← ho] at s₃ t₃' ⊢
    obtain ⟨e,he⟩ : ∃ e, e = τ*b/N := ⟨_,rfl⟩
    rw [← he] at s₁ s₂ s₃
    have f₁ : X*(1-p) ≤ b^2*e := (mul_le_mul_of_nonneg_right hX t₁').trans
      (mul_le_mul_of_nonneg_left s₁ (sq_nonneg b))
    have f₂ : -(1-q) ≤ (S-1)*(1-q) := by nlinarith [mul_nonneg hS.le t₂']
    have f₃ := mul_le_mul_of_nonneg_left f₁ hτ.le
    have f₄ := mul_le_mul_of_nonneg_left f₂ hτ.le
    have f₅ := mul_le_mul_of_nonneg_left s₂ hτ.le
    have f₆ : R/N = (τ+τ*b^2+1)*e := by rw [he]; unfold R; ring
    rw [f₆] at herr
    change τ*(X-S+1)-ε ≤ _
    linarith
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h a) (M.full a).le
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.prior.total,one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

end Marks
end Visibility

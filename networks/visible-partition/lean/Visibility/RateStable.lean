module
public import Visibility.RateRule
public import Visibility.DefectContinuity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Path stability from two approximate fixed points at two clock strengths. The errors
only need to be smaller than every power of the difference of the strengths.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t T : ℝ}

/-- The quadratic test of a path, bounded by the norm. -/
theorem test_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {k : ℕ} (p : Children L k) (i : L × L) (D : Dual L) :
    |D (test M p i)| ≤ b^k*((b/d*r)^2*radius D hd b r) := by
  let v₁ := vertex i.1
  let v₂ := vertex i.2
  let w₂ := weight M p v₂
  have hw₂ : 0 < w₂ := weight_pos M p v₂
  let g : L → ℝ := columnMean M (send M p v₂)
  have hg : ReplicaMetric.Box d b g := fun j => range_mean (g := M.kernel j) (hw j) (send M p v₂)
  let e : L → ℝ := fun a => value M p (vertex a) v₁/w₂
  have he : Near (b/d) g e := by
    intro a
    have h₁ := right_bound M hd hw p (vertex a) v₁ v₂
    have h₂ : value M p (vertex a) v₂ = w₂*g a := by
      change w₂*M.link (vertex a) (send M p v₂) = _
      rw [M.link_comm,← column_link,linear_vertex]
    have h₃ : 0 < value M p (vertex a) v₁ := value_pos M p _ _
    change |value M p (vertex a) v₁/w₂| ≤ _
    rw [abs_of_pos (div_pos h₃ hw₂),div_le_iff₀ hw₂]
    rw [h₂] at h₁
    linarith
  have hf : test M p i = w₂ • formk hd g (fun _ : Fin 2 => e) := by
    ext u
    have hl : 0 < linearTest g u := base_pos hd hg u
    have h₁ : value M p u v₂ = w₂*linearTest g u := by
      change w₂*M.link u (send M p v₂) = _
      rw [M.link_comm,← column_link]
    have h₂ : value M p u v₁ = w₂*linearTest e u := by
      have hh : value M p u v₁ = linearTest (fun a => value M p (vertex a) v₁) u := by
        change weight M p v₁*M.link u (send M p v₁) = ∑ a, _*_
        have h₃ (a : L) : value M p (vertex a) v₁ =
            weight M p v₁*columnMean M (send M p v₁) a := by
          change weight M p v₁*M.link (vertex a) (send M p v₁) = _
          rw [M.link_comm,← column_link,linear_vertex]
        simp only [h₃,mul_assoc,← Finset.mul_sum]
        rw [M.link_comm,← column_link]
        rfl
      rw [hh]
      unfold linearTest
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _ = w₂*(value M p (vertex a) v₁/w₂*u.val a)
      field_simp
    change value M p u v₁ ^ 2/value M p u v₂ = w₂*(formk hd g (fun _ : Fin 2 => e) u)
    rw [formk_const,h₁,h₂]
    change _ = w₂*(linearTest g u*(score hd g e u)^2)
    rw [score_value hd hg]
    field_simp
  rw [hf,map_smul,smul_eq_mul,abs_mul,abs_of_pos hw₂]
  have hb₀ : 0 < b := hd.trans_le hb
  have h₁ := formk_bound (D := D) hd hb hr hg (by positivity : 0 ≤ b/d) (fun _ : Fin 2 => he)
  have h₂ : w₂ ≤ b^k := weight_le M (fun i j => (hw i j).2) p v₂
  have h₃ := radius_nonneg D hd hb hr
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)

section chain
variable {c₁ : ℝ} {S : ℕ → L × L → L × L → ℝ}

omit [Fintype L] in
/-- Repeated doubling of the length. -/
theorem doubling_growth (hc : 0 < c₁) (_hS : ∀ k i a, 0 ≤ S k i a)
    (h : ∀ k i a, c₁*(S k i a)^2 ≤ 4*S (k+(k+1)) i i) {k : ℕ} {i a : L × L}
    (hk : 8/c₁ ≤ S k i a) (j : ℕ) :
    ∃ i' a', 4/c₁*2^(2^j) ≤ S (2^j*(k+1)-1) i' a' := by
  induction j with
  | zero =>
    refine ⟨i,a,?_⟩
    simp only [pow_zero,pow_one,one_mul,Nat.add_sub_cancel]
    exact (by ring : 4/c₁*2 = 8/c₁).le.trans hk
  | succ j ih =>
    obtain ⟨i',a',hi⟩ := ih
    refine ⟨i',i',?_⟩
    let m := 2^j*(k+1)-1
    have hm : 1 ≤ 2^j*(k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have he : 2^(j+1)*(k+1)-1 = m+(m+1) := by
      have : 2^(j+1)*(k+1) = 2*(2^j*(k+1)) := by ring
      omega
    rw [he]
    have hh := h m i' a'
    have hp : 0 ≤ 4/c₁*2^(2^j) := by positivity
    have hq : (4/c₁*2^(2^j))^2 ≤ (S m i' a')^2 := pow_le_pow_left₀ hp hi 2
    have h₁ : c₁*(4/c₁*2^(2^j))^2 ≤ 4*S (m+(m+1)) i' i' :=
      (mul_le_mul_of_nonneg_left hq hc.le).trans hh
    have h₂ : c₁*(4/c₁*2^(2^j))^2 = 4*(4/c₁*2^(2^(j+1))) := by
      rw [pow_succ 2 j,pow_mul]
      field_simp
    rw [h₂] at h₁
    linarith

omit [Fintype L] in
/-- A chain of doublings cannot respect a bound with a superpolynomially small error. -/
theorem doubling_bound (hc : 0 < c₁) (hS : ∀ k i a, 0 ≤ S k i a)
    (h : ∀ k i a, c₁*(S k i a)^2 ≤ 4*S (k+(k+1)) i i) {α δ Q E G : ℝ} {e k m : ℕ} (hα : 0 < α)
    (hα' : α < 1/2) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hE' : E ≤ 2^e) (_hδ : 0 ≤ δ)
    (hb : ∀ k i a, α*S k i a ≤ Q*(1+δ*E^(k+1))) (hG : G = Q*2*c₁/4+1)
    (hm : m = 2*(e*(k+1))) (hs : δ ≤ α^(m+1)) (hs' : α*G^m ≤ 1) (i a : L × L) :
    S k i a < 8/c₁ := by
  by_contra! hk
  have hG1 : 1 ≤ G := by rw [hG];have : 0 ≤ Q*2*c₁/4 := by positivity
                         linarith
  have hex : ∃ j : ℕ, G/α ≤ 2^(2^j) := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (G/α) (one_lt_two (α := ℝ))
    refine ⟨j,hj.le.trans ?_⟩
    exact pow_le_pow_right₀ one_le_two (Nat.lt_two_pow_self).le
  classical
  let j := Nat.find hex
  have hj : G/α ≤ 2^(2^j) := Nat.find_spec hex
  have hGα : 2 < G/α := by
    rw [lt_div_iff₀ hα]
    linarith
  have hj₀ : j ≠ 0 := by
    intro h₀
    rw [h₀,pow_zero,pow_one] at hj
    linarith
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hl' : (2:ℝ)^(2^l) < G/α := by
    have := Nat.find_min hex (m := l) (by change l < j;omega)
    exact not_le.mp this
  have hsq : (2:ℝ)^(2^j) ≤ (G/α)^2 := by
    rw [hl,pow_succ 2 l,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl'.le 2
  obtain ⟨i',a',hg⟩ := doubling_growth hc hS h hk j
  have hu := hb (2^j*(k+1)-1) i' a'
  have hm₁ : 1 ≤ 2^j*(k+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.sub_add_cancel hm₁] at hu
  have hp : E^(2^j*(k+1)) ≤ (G/α)^m := by
    calc
      _ ≤ ((2:ℝ)^e)^(2^j*(k+1)) := pow_le_pow_left₀ hE hE' _
      _ = ((2:ℝ)^(2^j))^(e*(k+1)) := by rw [← pow_mul,← pow_mul];ring_nf
      _ ≤ ((G/α)^2)^(e*(k+1)) := pow_le_pow_left₀ (by positivity) hsq _
      _ = _ := by rw [← pow_mul,hm]
  have hδE : δ*E^(2^j*(k+1)) ≤ 1 := by
    calc
      _ ≤ α^(m+1)*(G/α)^m := mul_le_mul hs hp (by positivity) (by positivity)
      _ = α*G^m := by rw [div_pow,pow_succ];field_simp
      _ ≤ 1 := hs'
  have h₁ : α*(4/c₁*2^(2^j)) ≤ Q*2 := by
    apply (mul_le_mul_of_nonneg_left hg hα.le).trans (hu.trans _)
    exact mul_le_mul_of_nonneg_left (by linarith) hQ
  have h₂ : G ≤ α*2^(2^j) := by
    rw [div_le_iff₀ hα] at hj
    linarith
  have h₃ : 4/c₁*G ≤ Q*2 := by
    have h₄ : 4/c₁*G ≤ 4/c₁*(α*2^(2^j)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    linarith
  rw [hG] at h₃
  have h₅ : 4/c₁*(Q*2*c₁/4+1) = Q*2+4/c₁ := by field_simp
  have h₆ : 0 < 4/c₁ := by positivity
  linarith

end chain

section source
variable [DecidableEq L] [Nonempty L] {J Z : Type*} [Fintype J] [Fintype Z] (W : Side L J)
  (H : Side L Z)

/-- Each letter of a path costs the gain of the clock, up to the residuals. -/
theorem source_step {ρ κ : ℝ} (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ht : 0 ≤ t) {x y : M.Domain} {s z : ℝ} (hs : 0 ≤ s)
    (_hz : s ≤ z) (hρ : 0 < ρ) (_hκ : 0 < κ)
    (hn : StrongNoise ρ ((z-s)*κ) (clockBP M W H ht y.property s) (clockBP M W H ht y.property z))
    {m : ℕ} (p : Children L m) (i a : L × L) :
    t*Star.eval (childDiff M x.val y.val (test M p i)) (meanLaw M (clock_continuous M W H ht hs) x y)+
        (z-s)*(κ*(MarkFlow.scale L*ρ)^2/4)*Walk.energy M p a i ≤
      benefit M x.val y.val i p+(Ordered.defect M W H ht hd b r x s+
        Ordered.defect M W H ht hd b r y z)*(b^m*(b/d*r)^2) := by
  let K := clock M W H ht s
  have hR := clock_rule M W H ht hs
  have h₁ := hn (test M p i) (supported M p i) ((MarkFlow.scale L*ρ)^2*Walk.energy M p a i/4)
    (div_nonneg (mul_nonneg (sq_nonneg _) (Walk.energy_nonneg M p a i)) (by norm_num))
    (fun u hu => (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr (noise_energy M hρ hu p a i))
  have h₂ := hR.child x y (test M p i)
  rw [mean_law_eval M hR.cont,← h₂]
  have e₁ := (abs_le.mp (test_bound hd hb hr hw p i
    (gap x.val (clockBP M W H ht x.property s)))).2
  have e₂ := (abs_le.mp (test_bound hd hb hr hw p i
    (gap y.val (clockBP M W H ht y.property z)))).1
  have h₃ : gap (K y).val (K x).val (test M p i) =
      Star.eval (test M p i) (clockBP M W H ht y.property s)-
        Star.eval (test M p i) (clockBP M W H ht x.property s) := rfl
  have h₄ : gap (clockBP M W H ht y.property z) (clockBP M W H ht y.property s) (test M p i) =
      Star.eval (test M p i) (clockBP M W H ht y.property z)-
        Star.eval (test M p i) (clockBP M W H ht y.property s) := rfl
  have h₅ : benefit M x.val y.val i p = Star.eval (test M p i) y.val-
      Star.eval (test M p i) x.val := rfl
  have h₆ : gap x.val (clockBP M W H ht x.property s) (test M p i) =
      Star.eval (test M p i) x.val-Star.eval (test M p i) (clockBP M W H ht x.property s) := rfl
  have h₇ : gap y.val (clockBP M W H ht y.property z) (test M p i) =
      Star.eval (test M p i) y.val-Star.eval (test M p i) (clockBP M W H ht y.property z) := rfl
  rw [h₆] at e₁
  rw [h₇] at e₂
  rw [h₄] at h₁
  rw [h₃,h₅]
  unfold Ordered.defect
  linarith only [h₁,e₁,e₂]

variable {χ : Law L} {μ ν : Law L} {α δ : ℝ}

omit [DecidableEq L] [Nonempty L] in
/-- Iterating the exact difference equation with an error at every step. -/
theorem source_score {Q E : ℝ} (ho : Astra.Refines μ ν) (ht : 0 ≤ t) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hE : 2 ≤ E) (hE' : t*b ≤ E)
    (h : ∀ {m : ℕ} (p : Children L m) (i a : L × L),
      t*Star.eval (childDiff M μ ν (test M p i)) χ+α*Walk.energy M p a i ≤
        benefit M μ ν i p+δ*(b^m*Q)) (k : ℕ) (a i : L × L) :
    α*score M t χ k a i ≤ benefit M μ ν i (Fin.elim0 : Children L 0)+Q*(δ*E^(k+1)) := by
  have hE₀ : 0 ≤ E := by linarith
  have hpos {m : ℕ} (p : Children L m) (i : L × L) : 0 ≤ benefit M μ ν i p :=
    gap_positive ho _ (supported M _ _)
  have hstep {m : ℕ} (p : Children L m) (i : L × L) :
      t*(∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure) ≤ benefit M μ ν i p+δ*(b^m*Q) := by
    have hh := h p i i
    unfold Star.eval at hh
    simp_rw [child_benefit] at hh
    linarith [mul_nonneg hα (Walk.energy_nonneg M p i i)]
  have hlow {m : ℕ} (p : Children L m) (i a : L × L) :
      α*Walk.energy M p a i ≤ benefit M μ ν i p+δ*(b^m*Q) := by
    have hh := h p i a
    unfold Star.eval at hh
    simp_rw [child_benefit] at hh
    have hi : 0 ≤ t*(∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure) :=
      mul_nonneg ht (integral_nonneg fun z => hpos _ _)
    linarith
  have hpow (k : ℕ) : (t*b)^k ≤ E^k := pow_le_pow_left₀ (mul_nonneg ht hb) hE' k
  have hiter (k : ℕ) : t^k*(∫ p, benefit M μ ν i p ∂draws χ k) ≤
      benefit M μ ν i (Fin.elim0 : Children L 0)+Q*(δ*E^k) := by
    induction k with
    | zero =>
      have hh (p : Children L 0) : benefit M μ ν i p = benefit M μ ν i Fin.elim0 :=
        congrArg (benefit M μ ν i) (Subsingleton.elim _ _)
      rw [funext hh,integral_const,probReal_univ,one_smul,pow_zero,one_mul,pow_zero,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hQ hδ)
    | succ k ih =>
      have hc : Continuous (Function.uncurry fun (p : Children L k) (z : Msg L) =>
          benefit M μ ν i (prepend z p)) :=
        (benefit_cont M μ ν i).comp (prepend_cont.comp (continuous_snd.prodMk continuous_fst))
      have hc' := continuous_parametric_integral_of_continuous (μ := χ.toMeasure) hc isCompact_univ
      rw [Measure.restrict_univ] at hc'
      have h₁ : t*(∫ p, ∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure ∂draws χ k) ≤
          (∫ p, benefit M μ ν i p ∂draws χ k)+δ*(b^k*Q) := by
        rw [← integral_const_mul]
        have hi := compact_int (μ := draws χ k) (benefit_cont M μ ν i (k := k))
        have hh := integral_mono (μ := draws χ k) (compact_int (continuous_const.mul hc'))
          (hi.add (integrable_const (δ*(b^k*Q)))) (fun p => hstep p i)
        rw [integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul] at hh
        exact hh
      rw [draws_cons χ k (benefit_cont M μ ν i),pow_succ,mul_assoc]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg ht k)
      have h₃ : t^k*(δ*(b^k*Q)) ≤ Q*(δ*E^k) := by
        have h₄ := mul_le_mul_of_nonneg_left (hpow k) (mul_nonneg hQ hδ)
        rw [mul_pow] at h₄
        linarith
      have h₅ : Q*(δ*E^k)*2 ≤ Q*(δ*E^(k+1)) := by
        have h₆ := mul_le_mul_of_nonneg_left hE
          (mul_nonneg hQ (mul_nonneg hδ (pow_nonneg hE₀ k)))
        rw [pow_succ]
        linarith
      rw [mul_add] at h₂
      have h₇ : t^k*(t*(∫ p, ∫ z, benefit M μ ν i (prepend z p) ∂χ.toMeasure ∂draws χ k)) ≤
          benefit M μ ν i (Fin.elim0 : Children L 0)+Q*(δ*E^(k+1)) := by linarith
      exact h₇
  have hp : Continuous (fun p : Children L k => α*Walk.energy M p a i) :=
    continuous_const.mul (Walk.energy_cont M a i)
  have hi := compact_int (μ := draws χ k) (benefit_cont M μ ν i (k := k))
  have hx := integral_mono (μ := draws χ k) (compact_int hp)
    (hi.add (integrable_const (δ*(b^k*Q)))) (fun p => hlow p i a)
  rw [integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hx
  rw [Walk.score,Walk.moment,mul_left_comm]
  have h₂ := mul_le_mul_of_nonneg_left hx (pow_nonneg ht k)
  have h₃ : t^k*(δ*(b^k*Q)) ≤ Q*(δ*E^k) := by
    have h₄ := mul_le_mul_of_nonneg_left (hpow k) (mul_nonneg hQ hδ)
    rw [mul_pow] at h₄
    linarith
  have h₅ : Q*(δ*E^k)*2 ≤ Q*(δ*E^(k+1)) := by
    have h₆ := mul_le_mul_of_nonneg_left hE (mul_nonneg hQ (mul_nonneg hδ (pow_nonneg hE₀ k)))
    rw [pow_succ]
    linarith
  rw [mul_add] at h₂
  linarith [hiter k]

end source
end Rate
end Visibility

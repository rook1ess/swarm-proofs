module
public import Visibility.RateGrow
public import Visibility.LinearBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Replace the children of a star by their class versions, one at a time. To first
order the value of a function that vanishes on class messages is the value of one
hidden child among visible ones.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}

/-- An operator that enlarges size bounds by a fixed factor. -/
def Spreads (M : SBM L) (π : Grouping L C) (A : Module.End ℝ C(Msg L,ℝ)) (c m₁ m₂ : ℝ) : Prop :=
  ∀ (f : C(Msg L,ℝ)) (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → Tame M π f α β γ →
    Tame M π (A f) (c*(α+(β*m₁+γ*m₂))) (c*β) (c*γ)

variable {A B : Module.End ℝ C(Msg L,ℝ)} {c m₁ m₂ : ℝ}

theorem Spreads.power (h : Spreads M π A c m₁ m₂) (hc : 0 ≤ c) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    {f : C(Msg L,ℝ)} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : Tame M π f α β γ) (k : ℕ) :
    Tame M π ((A^k) f) (c^k*(α+k*(β*m₁+γ*m₂))) (c^k*β) (c^k*γ) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have hs := h _ _ _ _ (by positivity) (by positivity) (by positivity) ih
    rw [pow_succ']
    refine Tame.mono hs (le_of_eq ?_) (le_of_eq (by ring)) (le_of_eq (by ring))
    push_cast
    ring

/-- The change of a function under one replaced child, after `k` insertions. -/
theorem replace_one (hA : Spreads M π A c m₁ m₂) (hB : Spreads M π B c m₁ m₂)
    (hab : Commute A B) (hc : 1 ≤ c) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) {N : C(Msg L,ℝ)} {α : ℝ}
    (hα : 0 ≤ α) (hN : Tame M π (A N-B N) α 0 0) (k : ℕ) :
    Tame M π ((A^k) N-(B^k) N) (k*c^k*α) 0 0 := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    have he : (A^(k+1)) N-(B^(k+1)) N = A ((A^k) N-(B^k) N)+(B^k) (A N-B N) := by
      have h := congrArg (fun T : Module.End ℝ C(Msg L,ℝ) => T N) (hab.pow_right k).eq
      change A ((B^k) N) = (B^k) (A N) at h
      rw [map_sub,map_sub,h,pow_succ' A,pow_succ B]
      change A ((A^k) N)-(B^k) (B N) = _
      abel
    have h₃ := hA _ _ _ _ (by positivity : 0 ≤ k*c^k*α) le_rfl le_rfl ih
    have h₄ := hB.power hc₀ h₁ h₂ hα le_rfl le_rfl hN k
    rw [he]
    refine Tame.mono (h₃.add h₄) ?_ (le_of_eq (by ring)) (le_of_eq (by ring))
    have hp := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : 0 ≤ c^k) hc) hα
    push_cast
    rw [pow_succ']
    linarith

theorem replace_all (hA : Spreads M π A c m₁ m₂) (hB : Spreads M π B c m₁ m₂)
    (hab : Commute A B) (hc : 1 ≤ c) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) {F N : C(Msg L,ℝ)} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hF : Tame M π (A F-B F-N) 0 β γ)
    (hN : Tame M π (A N-B N) α 0 0) (k : ℕ) :
    Tame M π ((A^k) F-(B^k) F-(k:ℝ) • (A^(k-1)) N)
      (k^2*c^k*(α+(β*m₁+γ*m₂))) (k*c^k*β) (k*c^k*γ) := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    have he : (A^(k+1)) F-(B^(k+1)) F-((k+1:ℕ):ℝ) • (A^(k+1-1)) N =
        A ((A^k) F-(B^k) F-(k:ℝ) • (A^(k-1)) N)+(B^k) (A F-B F-N)-((A^k) N-(B^k) N) := by
      have h := congrArg (fun T : Module.End ℝ C(Msg L,ℝ) => T F) (hab.pow_right k).eq
      change A ((B^k) F) = (B^k) (A F) at h
      have hk : (k:ℝ) • A ((A^(k-1)) N) = (k:ℝ) • (A^k) N := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · congr 1
          change (A*A^(k-1)) N = _
          rw [mul_pow_sub_one hk.ne']
      rw [map_sub,map_sub,map_sub,map_sub,map_smul,h,hk,pow_succ' A,pow_succ B]
      change A ((A^k) F)-(B^k) (B F)-((k+1:ℕ):ℝ) • (A^k) N = _
      rw [Nat.cast_succ,add_smul,one_smul]
      abel
    have h₃ := hA _ _ _ _ (by positivity : 0 ≤ k^2*c^k*(α+(β*m₁+γ*m₂)))
      (by positivity : 0 ≤ k*c^k*β) (by positivity : 0 ≤ k*c^k*γ) ih
    have h₄ := hB.power hc₀ h₁ h₂ le_rfl hβ hγ hF k
    have h₅ := replace_one hA hB hab hc h₁ h₂ hα hN k
    rw [he]
    have hp : c^k ≤ c*c^k := le_mul_of_one_le_left (by positivity) hc
    have hp₀ : 0 ≤ c^k := by positivity
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hq : c^(k+1) = c*c^k := pow_succ' c k
    refine Tame.mono ((h₃.add h₄).sub h₅) ?_ ?_ ?_ <;> rw [hq,Nat.cast_succ]
    · have hm : 0 ≤ β*m₁+γ*m₂ := by positivity
      have h₆ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ k*(β*m₁+γ*m₂)+k*α)
      have h₇ : 0 ≤ c*c^k*(α+(β*m₁+γ*m₂)) := by positivity
      have h₈ : 0 ≤ c*c^k*(k*α) := by positivity
      linarith only [h₆,h₇,h₈]
    · have h₆ := mul_le_mul_of_nonneg_right hp hβ
      linarith only [h₆]
    · have h₆ := mul_le_mul_of_nonneg_right hp hγ
      linarith only [h₆]

/-! ### Class messages -/

theorem class_of (g : C → ℝ) {w : Msg L}
    (h : ∀ a, w.val a = M.prior.weight a*g (π.val a)) : blur M π w = w := by
  have h₁ (e : C) : (aggregate π w).val e = (M.coarsePrior π).weight e*g e := by
    change (∑ a, if π.val a = e then w.val a else 0) = (∑ a, M.part π e a)*g e
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    unfold part
    split
    · rename_i ha
      rw [h,ha]
    · simp
  apply Subtype.ext
  funext a
  rw [blur_val,h₁,h,mul_div_cancel_left₀ _ (M.coarse_pos π _).ne']

theorem root_class (he : M.Equitable π) (t : ℝ) (v : Children L 0) :
    blur M π (M.root t v) = M.root t v := by
  apply class_of (fun e => Real.exp (-t*((M.quotient π).degree e-1))/M.mass t v)
  intro a
  change M.star t a v/M.mass t v = _
  rw [M.quotient_degree π he,SBM.star]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  ring

variable {Y : Type*} [Fintype Y] {W : Side L Y}

theorem post_class (hW : W.Coarse π) {u : Msg L} (hu : blur M π u = u) (y : Y) :
    blur M π (W.posterior y u) = W.posterior y u := by
  let r := Function.surjInv π.property
  have hr (a : L) : W.kernel a = W.kernel (r (π.val a)) :=
    hW _ _ (Function.surjInv_eq π.property (π.val a)).symm
  apply class_of (fun e => (W.kernel (r e)).weight y*
    ((aggregate π u).val e/(M.coarsePrior π).weight e)/W.weight y u)
  intro a
  change (W.kernel a).weight y*u.val a/W.weight y u = _
  rw [← hr a,show u.val a = (blur M π u).val a by rw [hu],blur_val]
  ring

/-- A bound on class messages passes to a star without children. -/
theorem start_bound (he : M.Equitable π) (hW : W.Coarse π) {t ε : ℝ} (ht : 0 ≤ t)
    {g : C(Msg L,ℝ)} (hg : ∀ x, blur M π x = x → |g x| ≤ ε) (v : Children L 0) :
    |M.test t (W.kernelTest g) v| ≤ Real.exp t*ε := by
  obtain ⟨b,_,hb⟩ := M.bound
  have hm : M.mass t v ≤ Real.exp t := by simpa using M.mass_upper hb ht v
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hg _ (root_class he t v))
  have h : |W.kernelTest g (M.root t v)| ≤ ε := by
    change |∑ y, W.weight y (M.root t v)*g (W.posterior y (M.root t v))| ≤ ε
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ y, W.weight y (M.root t v)*ε := Finset.sum_le_sum fun y _ => by
        rw [abs_mul,abs_of_pos (W.weight_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hg _ (post_class hW (root_class he t v) y))
          (W.weight_pos _ _).le
      _ = ε := by rw [← Finset.sum_mul,W.total,one_mul]
  rw [SBM.test,abs_mul,abs_of_pos (M.mass_pos _ _)]
  exact mul_le_mul hm h (abs_nonneg _) (Real.exp_pos _).le

theorem layer_succ (W : Side L Y) (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (k : ℕ) :
    layer M W t f μ (k+1) = layer M W t (grow M μ f) μ k := by
  unfold layer
  rw [first_out μ (M.test_cont _ (W.kernelTest f).continuous)]
  simp only [inserted_average]
  rfl

theorem layer_start (W : Side L Y) (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (k : ℕ) :
    layer M W t f μ k = M.test t (W.kernelTest ((grow M μ^k) f)) (Fin.elim0 : Children L 0) := by
  induction k generalizing f with
  | zero =>
    unfold layer
    have h (v : Children L 0) : M.test t (W.kernelTest f) v =
        M.test t (W.kernelTest f) (Fin.elim0 : Children L 0) := congrArg _ (Subsingleton.elim _ _)
    simp only [h,integral_const,probReal_univ,one_smul,pow_zero]
    rfl
  | succ k ih =>
    rw [layer_succ,ih,pow_succ]
    rfl

theorem start_linear (W : Side L Y) (t r : ℝ) (f g : C(Msg L,ℝ)) (v : Children L 0) :
    M.test t (W.kernelTest (f-r • g)) v =
      M.test t (W.kernelTest f) v-r*M.test t (W.kernelTest g) v := by
  have h : f-r • g = f+(-r) • g := by rw [neg_smul,sub_eq_add_neg]
  rw [h,kernel_add,kernel_scale]
  simp only [SBM.test,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem square_power (k : ℕ) : (k:ℝ)^2 ≤ 4^k := by
  have h : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    (k:ℝ)^2 ≤ (2^k)^2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h 2
    _ = 4^k := by rw [← pow_mul,mul_comm,pow_mul];norm_num

theorem sum_bound {f g : ℕ → ℝ} {S T : ℝ} (hf : HasSum f S) (hg : HasSum g T)
    (h : ∀ k, |f k| ≤ g k) : |S| ≤ T :=
  abs_le.mpr ⟨by
    have := hasSum_le (fun k => (abs_le.mp (h k)).1) hg.neg hf
    exact this,hasSum_le (fun k => (abs_le.mp (h k)).2) hf hg⟩

/-- The value of a star is the value with one hidden child, up to second order. -/
theorem one_child (he : M.Equitable π) {d b t : ℝ} (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (ht : 0 ≤ t) (hW : W.Coarse π) (μ : Law L)
    {F N : C(Msg L,ℝ)} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h₀ : ∀ x, blur M π x = x → F x = 0)
    (hF : Tame M π (grow M μ F-grow M (blurLaw M π μ) F-N) 0 β γ)
    (hN : Tame M π (grow M μ N-grow M (blurLaw M π μ) N) α 0 0) :
    |M.bpValue t μ (W.kernelTest F)-t*M.bpValue t μ (W.kernelTest N)| ≤
      Real.exp (t*(4*spread d b))*(α+(β*inner M π μ+γ*inner₂ M π μ)) := by
  let A := grow M μ
  let B := grow M (blurLaw M π μ)
  let c := spread d b
  let X := α+(β*inner M π μ+γ*inner₂ M π μ)
  let v : Children L 0 := Fin.elim0
  have hm₁ := inner_nonneg M π μ
  have hm₂ := inner₂_nonneg M π μ
  have hc : 1 ≤ c := spread_one hd hb hb'
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hX : 0 ≤ X := by positivity
  have hA : Spreads M π A c (inner M π μ) (inner₂ M π μ) := fun f α β γ h₁ h₂ h₃ h =>
    tame_grow he hd hb hw h₁ h₂ h₃ le_rfl le_rfl h
  have hB : Spreads M π B c (inner M π μ) (inner₂ M π μ) := fun f α β γ h₁ h₂ h₃ h =>
    tame_grow he hd hb hw h₁ h₂ h₃ ((inner_blur μ).le.trans hm₁) ((inner₂_blur μ).le.trans hm₂) h
  have hz (k : ℕ) : ∀ x, blur M π x = x → ((B^k) F) x = 0 := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      intro x hx
      rw [pow_succ']
      change grow M (blurLaw M π μ) ((B^k) F) x = 0
      rw [grow_blur]
      simp only [ih _ (attach_class he hx (blur_blur M π _)),mul_zero,integral_zero]
  have hk (k : ℕ) (x : Msg L) (hx : blur M π x = x) :
      |((A^k) F-(k:ℝ) • (A^(k-1)) N) x| ≤ k^2*c^k*X := by
    have h := replace_all hA hB (grow_comm M _ _) hc hm₁ hm₂ hα hβ hγ hF hN k x
    rw [rough_class M π hx] at h
    simpa only [ContinuousMap.sub_apply,hz k x hx,sub_zero,mul_zero,add_zero,
      zero_pow two_ne_zero] using h
  have s₁ : HasSum (fun k => pois t k*M.test t (W.kernelTest ((A^k) F)) v)
      (M.bpValue t μ (W.kernelTest F)) := by
    have h := M.bpValue_sum ht μ (W.kernelTest F)
    have h' (k : ℕ) := layer_start (M := M) W t F μ k
    unfold layer at h'
    simpa only [h'] using h
  have s₂ : HasSum (fun k => pois t k*((k:ℝ)*M.test t (W.kernelTest ((A^(k-1)) N)) v))
      (t*M.bpValue t μ (W.kernelTest N)) := by
    have h := (M.bpValue_sum ht μ (W.kernelTest N)).mul_left t
    have h' (k : ℕ) := layer_start (M := M) W t N μ k
    unfold layer at h'
    simp only [h'] at h
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero,
      Nat.add_sub_cancel]
    convert h using 1
    funext k
    rw [← mul_assoc,← mul_assoc,← pois_next]
    ring
  have s₃ := majorant_sum t 1 (4*c) X
  rw [mul_one] at s₃
  refine sum_bound (s₁.sub s₂) s₃ fun k => ?_
  rw [← mul_sub,← start_linear,abs_mul,abs_of_nonneg (pois_nonneg ht k),one_pow,mul_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht k)
  apply (start_bound he hW ht (hk k) v).trans
  rw [mul_pow,show (4:ℝ)^k*c^k*(Real.exp t*X) = Real.exp t*(4^k*c^k*X) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (square_power k)
    (by positivity)) hX

end Inside
end Visibility

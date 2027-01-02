module
public import Visibility.RateFlat

@[expose] public section
noncomputable section
namespace Visibility

/-!
Scalar parts of the penalized comparison of two networks: the scale of a size,
a smooth barrier, the change of the penalties when one vertex is removed, and
the choice of an almost maximal state.
-/
namespace Rate
open Filter Topology Real

/-- The scale of a network with a vertices. -/
def grade (a : ℕ) : ℝ := (1/(a:ℝ))^(1/8:ℝ)

theorem grade_pos {a : ℕ} (h : 0 < a) : 0 < grade a := by
  have : (0:ℝ) < a := Nat.cast_pos.mpr h
  exact rpow_pos_of_pos (by positivity) _

theorem grade_nonneg (a : ℕ) : 0 ≤ grade a := rpow_nonneg (by positivity) _

theorem grade_one {a : ℕ} (h : 0 < a) : grade a ≤ 1 := by
  have h₀ : (0:ℝ) < a := Nat.cast_pos.mpr h
  have h₁ : (1:ℝ) ≤ a := Nat.one_le_cast.mpr h
  exact rpow_le_one (by positivity) ((div_le_one h₀).mpr h₁) (by norm_num)

theorem grade_eight (a : ℕ) : grade a^8 = 1/(a:ℝ) := by
  unfold grade
  rw [← rpow_natCast,← rpow_mul (by positivity)]
  norm_num

theorem grade_four (a : ℕ) : grade a^4 = 1/√(a:ℝ) := by
  have h : (grade a^4)^2 = (1/√(a:ℝ))^2 := by
    rw [← pow_mul,div_pow,sq_sqrt (Nat.cast_nonneg a),one_pow]
    exact grade_eight a
  exact (pow_left_inj₀ (pow_nonneg (grade_nonneg a) 4) (by positivity) two_ne_zero).mp h

theorem grade_anti {a c : ℕ} (h : 0 < a) (hac : a ≤ c) : grade c ≤ grade a :=
  rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (Nat.cast_pos.mpr h)
    (Nat.cast_le.mpr hac)) (by norm_num)

/-- One vertex changes the penalty by the penalty of one vertex. -/
theorem grade_drop {a : ℕ} (h : 0 < a) :
    ((a+1:ℕ):ℝ)*(grade a^4-grade (a+1)^4) ≤ grade (a+1)^4 := by
  rw [grade_four,grade_four]
  have h₁ : (1:ℝ) ≤ a := Nat.one_le_cast.mpr h
  let x := √(a:ℝ)
  let y := √((a+1:ℕ):ℝ)
  have hx : 1 ≤ x := one_le_sqrt.mpr h₁
  have hx' : x^2 = a := sq_sqrt (by linarith only [h₁])
  have hy' : y^2 = ((a+1:ℕ):ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hy₀ : 0 ≤ y := sqrt_nonneg _
  have he : y^2 = x^2+1 := by rw [hx',hy'];push_cast;ring
  have hy : 1 ≤ y := by
    apply le_sqrt_of_sq_le
    push_cast
    linarith only [h₁]
  have hxy : x ≤ y := le_of_sq_le_sq (by linarith only [he]) hy₀
  have h₂ : (y-x)*(y+x) = 1 := by linarith only [he]
  have h₃ : y^2 ≤ x*(y+x) := by nlinarith only [hx,hy,he]
  have h₄ : y^2*(y-x) ≤ x := by
    have := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hxy)
    have e : x*(y+x)*(y-x) = x := by linear_combination x*h₂
    rwa [e] at this
  have hx₀ : 0 < x := by linarith only [hx]
  have hy₁ : 0 < y := by linarith only [hy]
  suffices hs : y^2*(1/x-1/y) ≤ 1/y by
    rw [hy'] at hs
    exact hs
  have e : y^2*(1/x-1/y) = y^2*(y-x)/(x*y) := by field_simp
  rw [e,div_le_div_iff₀ (by positivity) hy₁]
  have := mul_le_mul_of_nonneg_right h₄ hy₀
  linarith only [this]

theorem reward_mono {A p q h : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hh : 0 ≤ h) :
    reward A p h ≤ reward A q h := by
  have hq := hp.trans_le hpq
  unfold reward
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg A)
  have g₁ : p^4 ≤ q^4 := pow_le_pow_left₀ hp.le hpq 4
  have h₁ : p^4*h/(p^4+h) ≤ q^4*h/(q^4+h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right g₁ (mul_nonneg hh hh)
    linarith only [this]
  let x := √(h+p^4)
  let y := √(h+q^4)
  have hx : 0 < x := sqrt_pos.mpr (by positivity)
  have hy : 0 < y := sqrt_pos.mpr (by positivity)
  have hx' : x^2 = h+p^4 := sq_sqrt (by positivity)
  have hy' : y^2 = h+q^4 := sq_sqrt (by positivity)
  have h₂ : p^3*y ≤ q^3*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hx',hy']
    have g₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hpq 6) hh
    have g₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpq 2)
      (show 0 ≤ p^4*q^4 by positivity)
    linarith only [g₂,g₃]
  have h₃ : p^3*(y+q^2) ≤ q^3*(x+p^2) := by
    have := mul_le_mul_of_nonneg_left hpq (show 0 ≤ p^2*q^2 by positivity)
    linarith only [this,h₂]
  have e₁ : x-p^2 = h/(x+p^2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hx'
  have e₂ : y-q^2 = h/(y+q^2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hy'
  have h₄ : p^3*(x-p^2) ≤ q^3*(y-q^2) := by
    rw [e₁,e₂,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h₃ hh
    linarith only [this]
  change p^4*h/(p^4+h)+2*p^3*(x-p^2) ≤ q^4*h/(q^4+h)+2*q^3*(y-q^2)
  linarith only [h₁,h₄]

/-- A convex barrier. -/
def bar (x : ℝ) := (max 0 x)^2

theorem bar_nonneg (x : ℝ) : 0 ≤ bar x := sq_nonneg _

theorem bar_mono : Monotone bar := fun _ _ h =>
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 h) 2

theorem bar_zero {x : ℝ} (h : x ≤ 0) : bar x = 0 := by
  rw [bar,max_eq_left h]
  norm_num

theorem bar_expand (x y : ℝ) : |bar y-bar x-2*max 0 x*(y-x)| ≤ (y-x)^2 := by
  unfold bar
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_left hx,max_eq_left hy]
    have := sq_nonneg (y-x)
    simpa using this
  · rw [max_eq_left hx,max_eq_right hy,abs_le]
    constructor <;> nlinarith
  · rw [max_eq_right hx,max_eq_left hy,abs_le]
    constructor <;> nlinarith
  · rw [max_eq_right hx,max_eq_right hy,abs_le]
    constructor <;> nlinarith

theorem bar_step (x : ℝ) {y : ℝ} : bar (x+y) ≤ bar x+2*max 0 x*y+y^2 := by
  have h := (le_abs_self _).trans (bar_expand x (x+y))
  rw [add_sub_cancel_left] at h
  linarith only [h]

theorem bar_deriv (x : ℝ) : HasDerivAt bar (2*max 0 x) x := by
  rw [hasDerivAt_iff_isLittleO]
  have h₁ : (fun y => bar y-bar x-(y-x)•(2*max 0 x)) =O[𝓝 x] fun y => (y-x)^2 := by
    apply Asymptotics.IsBigO.of_bound 1
    refine Eventually.of_forall fun y => ?_
    rw [smul_eq_mul,mul_comm (y-x),one_mul,norm_eq_abs,norm_eq_abs,abs_of_nonneg (sq_nonneg (y-x))]
    exact bar_expand x y
  apply h₁.trans_isLittleO
  have h₂ : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    have : Tendsto (fun y => y-x) (𝓝 x) (𝓝 (x-x)) := (continuous_id.sub continuous_const).tendsto x
    rwa [sub_self] at this
  exact (Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto h₂

/-- The penalty of the smaller network. -/
def fine (A : ℝ) (a : ℕ) (t h : ℝ) := reward A (grade a) h-A*grade a^4*(1+t)

/-- The reward for the larger network. -/
def rank (δ : ℝ) (N a : ℕ) := δ*log ((a:ℝ)/N)

theorem fine_drop {A s t T h : ℝ} (hA : 0 ≤ A) {a : ℕ} (h₀ : 0 < a) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    ((a+1:ℕ):ℝ)*(fine A (a+1) t h-fine A a s h) ≤ A*grade (a+1)^4*(1+T) := by
  have h₁ := reward_mono (A := A) (grade_pos (Nat.succ_pos a)) (grade_anti h₀ (Nat.le_succ a)) hh
  have h₂ := grade_drop h₀
  have h₃ : grade (a+1)^4 ≤ grade a^4 :=
    pow_le_pow_left₀ (grade_nonneg _) (grade_anti h₀ (Nat.le_succ a)) 4
  have h₄ : fine A (a+1) t h-fine A a s h ≤ A*(grade a^4-grade (a+1)^4)*(1+T) := by
    have g₁ : A*grade a^4*(1+s) ≤ A*grade a^4*(1+t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hst]) (by positivity)
    have g₂ : A*(grade a^4-grade (a+1)^4)*(1+t) ≤ A*(grade a^4-grade (a+1)^4)*(1+T) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (mul_nonneg hA (sub_nonneg.mpr h₃))
    unfold fine
    change reward A (grade (a+1)) h ≤ reward A (grade a) h at h₁
    linarith only [g₁,g₂,h₁]
  have hn : (0:ℝ) ≤ ((a+1:ℕ):ℝ) := Nat.cast_nonneg _
  apply (mul_le_mul_of_nonneg_left h₄ hn).trans
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A*(1+T) by
    have : 0 ≤ T := hs.trans (hst.trans ht)
    positivity)
  linarith only [h₅]

theorem fine_time {A s t h : ℝ} (hA : 0 ≤ A) (a : ℕ) (hst : s ≤ t) : fine A a t h ≤ fine A a s h := by
  have : A*grade a^4*(1+s) ≤ A*grade a^4*(1+t) :=
    mul_le_mul_of_nonneg_left (by linarith only [hst])
      (mul_nonneg hA (pow_nonneg (grade_nonneg a) 4))
  unfold fine
  linarith only [this]

theorem rank_drop {δ : ℝ} (hδ : 0 ≤ δ) {N a : ℕ} (hN : 0 < N) (h₀ : 0 < a) :
    ((a+1:ℕ):ℝ)*(rank δ N (a+1)-rank δ N a) ≤ 2*δ := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have ha : (0:ℝ) < a := Nat.cast_pos.mpr h₀
  have ha' : (1:ℝ) ≤ a := Nat.one_le_cast.mpr h₀
  have hb : (0:ℝ) < ((a+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
  have h₁ : log (((a+1:ℕ):ℝ)/N)-log ((a:ℝ)/N) ≤ 1/a := by
    rw [← log_div (by positivity) (by positivity)]
    have e : ((a+1:ℕ):ℝ)/N/((a:ℝ)/N) = 1+1/a := by
      push_cast
      field_simp
    rw [e]
    have := log_le_sub_one_of_pos (show 0 < 1+1/(a:ℝ) by positivity)
    linarith only [this]
  have h₂ : ((a+1:ℕ):ℝ)*(1/a) ≤ 2 := by
    rw [mul_one_div,div_le_iff₀ ha]
    push_cast
    linarith only [ha']
  unfold rank
  calc
    _ = δ*(((a+1:ℕ):ℝ)*(log (((a+1:ℕ):ℝ)/N)-log ((a:ℝ)/N))) := by ring
    _ ≤ δ*(((a+1:ℕ):ℝ)*(1/a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hb.le) hδ
    _ ≤ δ*2 := mul_le_mul_of_nonneg_left h₂ hδ
    _ = _ := by ring

theorem rank_nonpos {δ : ℝ} (hδ : 0 ≤ δ) {N a : ℕ} (h : a ≤ N) : rank δ N a ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos hδ
  apply log_nonpos (by positivity)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg N)

/-- The two penalties, when the first network is the smaller one or the larger one. -/
def bonus (σ : Bool) (A δ : ℝ) (N a c : ℕ) (t h : ℝ) :=
  bif σ then fine A a t h+rank δ N c else fine A c t h+rank δ N a

def lower (σ : Bool) (a c : ℕ) := bif σ then a else c
def upper (σ : Bool) (a c : ℕ) := bif σ then c else a

theorem bonus_eq (σ : Bool) (A δ : ℝ) (N a c : ℕ) (t h : ℝ) :
    bonus σ A δ N a c t h = fine A (lower σ a c) t h+rank δ N (upper σ a c) := by
  cases σ <;> rfl

section drops
variable {σ : Bool} {A δ s t T h : ℝ} {N a c : ℕ}

theorem first_drop (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hN : 0 < N) (ha : 0 < a) (hh : 0 ≤ h)
    (ht₀ : 0 ≤ t) (ht : t ≤ T) :
    ((a+1:ℕ):ℝ)*(bonus σ A δ N (a+1) c t h-bonus σ A δ N a c t h) ≤
      A*grade (lower σ (a+1) c)^4*(1+T)+2*δ := by
  have hT : 0 ≤ T := ht₀.trans ht
  cases σ
  · have := rank_drop (N := N) hδ hN ha
    have h₁ : 0 ≤ A*grade c^4*(1+T) := by
      have := grade_nonneg c
      positivity
    change ((a+1:ℕ):ℝ)*(fine A c t h+rank δ N (a+1)-(fine A c t h+rank δ N a)) ≤
      A*grade c^4*(1+T)+2*δ
    linarith only [this,h₁]
  · have := fine_drop hA ha hh ht₀ le_rfl ht
    change ((a+1:ℕ):ℝ)*(fine A (a+1) t h+rank δ N c-(fine A a t h+rank δ N c)) ≤
      A*grade (a+1)^4*(1+T)+2*δ
    linarith only [this,hδ]

theorem second_drop (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hN : 0 < N) (hc : 0 < c) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ((c+1:ℕ):ℝ)*(bonus σ A δ N a (c+1) t h-bonus σ A δ N a c s h) ≤
      A*grade (lower σ a (c+1))^4*(1+T)+2*δ := by
  have hT : 0 ≤ T := (hs.trans hst).trans ht
  cases σ
  · have := fine_drop hA hc hh hs hst ht
    change ((c+1:ℕ):ℝ)*(fine A (c+1) t h+rank δ N a-(fine A c s h+rank δ N a)) ≤
      A*grade (c+1)^4*(1+T)+2*δ
    linarith only [this,hδ]
  · have := rank_drop (N := N) hδ hN hc
    have h₁ : 0 ≤ A*grade a^4*(1+T) := by
      have := grade_nonneg a
      positivity
    have h₂ := mul_le_mul_of_nonneg_left (fine_time (h := h) hA a hst) (Nat.cast_nonneg (α := ℝ) (c+1))
    change ((c+1:ℕ):ℝ)*(fine A a t h+rank δ N (c+1)-(fine A a s h+rank δ N c)) ≤
      A*grade a^4*(1+T)+2*δ
    linarith only [this,h₁,h₂]
end drops

/-- An almost maximal member of a family, at an exact maximum of this member. -/
theorem near_max {P X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {S : Set P}
    {f : P → X → ℝ} (hc : ∀ p ∈ S, ContinuousOn (f p) K) {B τ : ℝ} (hB : ∀ p ∈ S, ∀ x ∈ K, f p x ≤ B)
    (hτ : 0 < τ) {p₀ : P} {x₀ : X} (hp : p₀ ∈ S) (hx : x₀ ∈ K) :
    ∃ p ∈ S, ∃ x ∈ K, (∀ y ∈ K, f p y ≤ f p x) ∧ ∀ p' ∈ S, ∀ y ∈ K, f p' y ≤ f p x+τ := by
  let V : Set ℝ := {v | ∃ p ∈ S, ∃ x ∈ K, f p x = v}
  have hV : BddAbove V := ⟨B,by rintro v ⟨p,hp,x,hx,rfl⟩;exact hB p hp x hx⟩
  have hn : V.Nonempty := ⟨_,p₀,hp,x₀,hx,rfl⟩
  obtain ⟨v,⟨p,hp',x₁,hx₁,rfl⟩,hv⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup V) hτ)
  obtain ⟨x,hx',hm⟩ := hK.exists_isMaxOn ⟨x₀,hx⟩ (hc p hp')
  refine ⟨p,hp',x,hx',fun y hy => hm hy,fun p' hp'' y hy => ?_⟩
  have h₁ : f p' y ≤ sSup V := le_csSup hV ⟨p',hp'',y,hy,rfl⟩
  have h₂ : f p x₁ ≤ f p x := hm hx₁
  linarith only [h₁,h₂,hv]

end Rate
end Visibility

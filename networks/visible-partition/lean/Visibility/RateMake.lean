module
public import Visibility.RateFound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Removing one vertex at an almost maximal state, and the resulting contact. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L}
  {d b D T h₁ C₃ A δ X₀ τ : ℝ} {k₀ k₁ N₀ N₁ : ℕ} {σ : Bool}

theorem drop_first {m c : ℕ} (h₁ : k₀ < lower σ (m+1) c) (h₂ : lower σ (m+1) c ≤ k₁)
    (h₃ : N₀ < upper σ (m+1) c) (h₄ : upper σ (m+1) c ≤ N₁) :
    k₀ ≤ lower σ m c ∧ lower σ m c ≤ k₁ ∧ N₀ ≤ upper σ m c ∧ upper σ m c ≤ N₁ := by
  cases σ
  · change k₀ < c at h₁
    change c ≤ k₁ at h₂
    change N₀ < m+1 at h₃
    change m+1 ≤ N₁ at h₄
    change k₀ ≤ c ∧ c ≤ k₁ ∧ N₀ ≤ m ∧ m ≤ N₁
    omega
  · change k₀ < m+1 at h₁
    change m+1 ≤ k₁ at h₂
    change N₀ < c at h₃
    change c ≤ N₁ at h₄
    change k₀ ≤ m ∧ m ≤ k₁ ∧ N₀ ≤ c ∧ c ≤ N₁
    omega

theorem drop_second {a n : ℕ} (h₁ : k₀ < lower σ a (n+1)) (h₂ : lower σ a (n+1) ≤ k₁)
    (h₃ : N₀ < upper σ a (n+1)) (h₄ : upper σ a (n+1) ≤ N₁) :
    k₀ ≤ lower σ a n ∧ lower σ a n ≤ k₁ ∧ N₀ ≤ upper σ a n ∧ upper σ a n ≤ N₁ := by
  cases σ
  · change k₀ < n+1 at h₁
    change n+1 ≤ k₁ at h₂
    change N₀ < a at h₃
    change a ≤ N₁ at h₄
    change k₀ ≤ n ∧ n ≤ k₁ ∧ N₀ ≤ a ∧ a ≤ N₁
    omega
  · change k₀ < a at h₁
    change a ≤ k₁ at h₂
    change N₀ < n+1 at h₃
    change n+1 ≤ N₁ at h₄
    change k₀ ≤ a ∧ a ≤ k₁ ∧ N₀ ≤ n ∧ n ≤ N₁
    omega

namespace Peak
section
variable {Z : Type u} [Fintype Z] {H : Side L Z} {J : Type} [Fintype J] {W : Side L J} {κ₀ : ℝ}
  {t h : ℝ} (S : Scheme M H d b D T h₁ C₃ A δ X₀ k₀ k₁ N₀ N₁)
include S

omit [Nonempty L] in
theorem first_jump {m c : ℕ} [NeZero m] [NeZero c]
    (P : Peak M H σ A δ C₃ (markCost d b+1) X₀ (launch d b A k₁) T (2*h₁) τ k₀ k₁ N₀ N₁
      W κ₀ (m+1) c t h) (hτ₀ : 0 ≤ τ) (hτ : N₁*τ ≤ δ) :
    -(A*grade (lower σ (m+1) c)^4*(1+T)+3*δ) ≤ ((m+1:ℕ):ℝ)*
      (priceGraph M W H (m+1) t (moment 1*h)-priceGraph M W H m t (moment 1*h)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : 0 < N₁ := by have := S.two_le;have := S.order₁;have := S.order₂;have := S.order₃;omega
  have hp := drop_first (P.more_low S) P.high (P.more_start S) P.stop
  have h₁ := P.near ⟨J,W,κ₀,m,c⟩ ⟨P.budget,P.mom,hp⟩ t P.time h P.strength
  change value M W H σ A δ N₁ C₃ (markCost d b+1) X₀ κ₀ m c t h ≤ _ at h₁
  have h₂ := first_drop (σ := σ) (A := A) (δ := δ) (N := N₁) (c := c) S.amp_pos.le S.rate.le hN hm
    P.strength.1 (P.time_pos S).le P.time.2
  have h₃ : ((m+1:ℕ):ℝ)*τ ≤ δ := by
    have := (order_high (S.order₂.trans S.order₃) P.high P.stop).1
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) hτ₀).trans hτ
  have hn : (0:ℝ) ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
  unfold value at h₁
  have h₄ : priceGraph M W H m t (moment 1*h)+bonus σ A δ N₁ m c t h ≤
      priceGraph M W H (m+1) t (moment 1*h)+bonus σ A δ N₁ (m+1) c t h+τ := by
    linarith only [h₁]
  have h₅ := mul_le_mul_of_nonneg_left h₄ hn
  linarith only [h₂,h₃,h₅]

omit [Fintype L] [DecidableEq L] [Nonempty L] [Fintype Z] S in
theorem old_range {n : ℕ} (hn : 0 < n) (ht : 0 < t) : t/2 ≤ oldDensity n t ∧ oldDensity n t ≤ t := by
  have hn₁ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  unfold oldDensity
  rw [div_mul_eq_mul_div]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hn₁ ht.le]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [ht]

omit [Nonempty L] in
theorem second_jump {a n : ℕ} [NeZero a] [NeZero n]
    (P : Peak M H σ A δ C₃ (markCost d b+1) X₀ (launch d b A k₁) T (2*h₁) τ k₀ k₁ N₀ N₁
      W κ₀ a (n+1) t h) (hτ₀ : 0 ≤ τ) (hτ : N₁*τ ≤ δ) :
    ((n+1:ℕ):ℝ)*(avg (priceGraph M W H (n+1) t) h-avg (priceGraph M W H n (oldDensity n t)) h) ≤
      ((n+1:ℕ):ℝ)*(priceGraph M W H a t (moment 1*h)-
        priceGraph M W H a (oldDensity n t) (moment 1*h))+
        (A*grade (lower σ a (n+1))^4*(1+T)+3*δ) := by
  have hm : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < N₁ := by have := S.two_le;have := S.order₁;have := S.order₂;have := S.order₃;omega
  have ht := P.time_pos S
  have ho := old_range hm ht
  have hr : oldDensity n t ∈ Set.Icc (launch d b A k₁) T :=
    ⟨by linarith [P.late S],ho.2.trans P.time.2⟩
  have hp := drop_second (P.more_low S) P.high (P.more_start S) P.stop
  have h₁ := P.near ⟨J,W,κ₀,a,n⟩ ⟨P.budget,P.mom,hp⟩ _ hr h P.strength
  change value M W H σ A δ N₁ C₃ (markCost d b+1) X₀ κ₀ a n (oldDensity n t) h ≤ _ at h₁
  have h₂ := second_drop (σ := σ) (A := A) (δ := δ) (N := N₁) (a := a) S.amp_pos.le S.rate.le hN hm
    P.strength.1 (S.start_pos.trans_le hr.1).le ho.2 P.time.2
  have h₃ : ((n+1:ℕ):ℝ)*τ ≤ δ := by
    have := (order_high (S.order₂.trans S.order₃) P.high P.stop).2
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) hτ₀).trans hτ
  have hB : 0 ≤ markCost d b+1 := by
    have := S.low
    unfold markCost
    positivity
  have h₆ : bar ((markCost d b+1)*oldDensity n t+κ₀-X₀) ≤ bar ((markCost d b+1)*t+κ₀-X₀) :=
    bar_mono (by linarith [mul_le_mul_of_nonneg_left ho.2 hB])
  have hn : (0:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  unfold value at h₁
  have h₄ : avg (priceGraph M W H (n+1) t) h-avg (priceGraph M W H n (oldDensity n t)) h ≤
      priceGraph M W H a t (moment 1*h)-priceGraph M W H a (oldDensity n t) (moment 1*h)+
      (bonus σ A δ N₁ a (n+1) t h-bonus σ A δ N₁ a n (oldDensity n t) h)+τ := by
    linarith only [h₁,h₆]
  have h₅ := mul_le_mul_of_nonneg_left h₄ hn
  linarith only [h₂,h₃,h₅]
end
end Peak

variable {I : Type u} [Fintype I] {R : I → Side L Bool}

/-- A positive value of the base state produces a contact. -/
theorem contact_exists (S : Scheme M (simultaneous R) d b D T h₁ C₃ A δ X₀ k₀ k₁ N₀ N₁) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) {a₀ c₀ : ℕ} [NeZero a₀] [NeZero c₀] (hl : lower σ a₀ c₀ = k₁)
    (hu : upper σ a₀ c₀ = N₁)
    (hbase : 0 < value M (Side.empty L) (simultaneous R) σ A δ N₁ C₃ (markCost d b+1) X₀ 0
      a₀ c₀ s 0) :
    ∃ c : Contact M (simultaneous R) d b D T h₁ (2*h₁) C₃ (markCost d b),
      c.A = A ∧ c.q = grade (lower σ (c.m+1) (c.n+1)) ∧ k₀ ≤ c.m+1 ∧ k₀ ≤ c.n+1 ∧
      lower σ (c.m+1) (c.n+1) ≤ k₁ ∧ N₀ ≤ upper σ (c.m+1) (c.n+1) ∧
      Contact.Jumps c (A*c.q^4*(1+T)+3*δ) := by
  let base := value M (Side.empty L) (simultaneous R) σ A δ N₁ C₃ (markCost d b+1) X₀ 0 a₀ c₀ s 0
  have hk₁ : 0 < k₁ := by have := S.two_le;have := S.order₁;omega
  have hN₁ : 0 < N₁ := by have := S.order₂;have := S.order₃;omega
  have hk : (0:ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  have hN : (0:ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hr : 0 < rare d b k₁ N₁ := by
    have h₁ := column_nonneg S.low S.pos N₁
    have h₂ := S.pos
    have h₃ := S.low
    unfold rare markCost
    positivity
  have hδ := S.rate
  have hb₀ : 0 < base := hbase
  let τ := min (base/2) (min (δ/N₁) (rare d b k₁ N₁/(2*k₁)))
  have hτ : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτ₁ : τ < base := (min_le_left _ _).trans_lt (by linarith only [hb₀])
  have hτ₂ : N₁*τ ≤ δ := by
    have : τ ≤ δ/N₁ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hN] at this
    linarith only [this]
  have hτ₃ : 2*k₁*τ ≤ rare d b k₁ N₁ := by
    have : τ ≤ rare d b k₁ N₁/(2*k₁) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  obtain ⟨J,_,W,κ₀,a,c,_,_,t,h,P⟩ := S.exists_peak hs hl hu hbase hτ hτ₁
  have ho := S.order_all P.low P.start
  have hk₀ := S.two_le
  obtain ⟨m,rfl⟩ : ∃ m, a = m+1 := ⟨a-1,by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, c = n+1 := ⟨c-1,by omega⟩
  have hm := S.sizes m ho.1
  have hn := S.sizes n ho.2
  have : NeZero m := ⟨hm.1.ne'⟩
  have : NeZero n := ⟨hn.1.ne'⟩
  have hle := order_le ((P.high.trans S.order₂).trans P.start)
  have hq := grade_pos (lower_pos σ (m+1) (n+1))
  have hcount {k : ℕ} (hk : lower σ (m+1) (n+1) ≤ k) :
      1/(k:ℝ) ≤ grade (lower σ (m+1) (n+1))^8 := by
    rw [grade_eight]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (lower_pos σ (m+1) (n+1)))
      (Nat.cast_le.mpr hk)
  have ht := P.time_pos S
  let C : Contact M (simultaneous R) d b D T h₁ (2*h₁) C₃ (markCost d b) :=
    { J := J, W := W, m := m, n := n, A := A, q := grade (lower σ (m+1) (n+1)), t := t, h := h,
      pen := 2*max 0 ((markCost d b+1)*t+κ₀-X₀)
      mom := fun s a => (P.mom s a).trans (P.budget_le S)
      time := ht
      top := P.time.2
      small₁ := small_time hm.2 ⟨ht,by linarith [P.time.2]⟩
      small₂ := small_time hn.2 ⟨ht,by linarith [P.time.2]⟩
      amp := by linarith [S.amp]
      scale := hq
      one := grade_one (lower_pos σ (m+1) (n+1))
      count₁ := hcount hle.1
      count₂ := hcount hle.2
      strength := P.strength_pos S
      width := P.width_le S
      room := by linarith [P.width_le S]
      pen_nonneg := by positivity
      rate := by
        have := S.low
        unfold markCost
        positivity
      maximal := fun h' hh hh' => P.maximal hh hh'
      slope := P.slope S
      probe := fun g hg => P.probe S hτ₃ hg }
  exact ⟨C,rfl,rfl,ho.1,ho.2,P.high,P.start,⟨P.first_jump S hτ.le hτ₂,P.second_jump S hτ.le hτ₂,
    P.level S⟩⟩

end Rate
end Visibility

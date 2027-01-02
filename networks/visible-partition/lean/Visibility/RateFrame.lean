module
public import Visibility.RateMake
public import Visibility.EntropyLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The choice of the constants, and the contacts produced by violations of the rate. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u

theorem time_choice {t G B : ℝ} (ht : 0 < t) (hG : 0 < G) (hB : 1 ≤ B) :
    ∃ T : ℝ, 0 < T ∧ 2*t ≤ T ∧ 2*(T*G) < bar (B*T-B*(2*t)) := by
  let x := 2*G+4*t+1
  have hx : 0 < x := by unfold x;positivity
  refine ⟨2*t+x,by positivity,by linarith,?_⟩
  have h₁ : x ≤ B*(2*t+x)-B*(2*t) := by
    have := mul_le_mul_of_nonneg_right hB hx.le
    linarith only [this]
  apply lt_of_lt_of_le _ (bar_mono h₁)
  rw [bar,max_eq_right hx.le]
  have h₂ : x^2 = x*(2*G)+x*(4*t+1) := by unfold x;ring
  have h₃ : 2*G*(4*t+1) ≤ x*(4*t+1) :=
    mul_le_mul_of_nonneg_right (by unfold x;linarith only [ht]) (by positivity)
  have h₄ := mul_pos ht hG
  rw [h₂]
  linarith only [h₃,h₄,hG]

theorem budget_choice {T G : ℝ} (hT : 0 < T) (hG : 0 < G) (X₀ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ κ₀, D < exp κ₀ → 2*(T*G) < bar (κ₀-X₀) := by
  refine ⟨exp (X₀+(2*(T*G)+1)),exp_pos _,fun κ₀ h => ?_⟩
  have h₁ := exp_lt_exp.mp h
  have h₂ := mul_pos hT hG
  apply lt_of_lt_of_le _ (bar_mono (show 2*(T*G)+1 ≤ κ₀-X₀ by linarith only [h₁]))
  rw [bar,max_eq_right (by positivity)]
  nlinarith only [h₂]

theorem size_choice {T b : ℝ} (hT : 0 < T) (hb : 1 ≤ b) (N : ℕ) :
    ∃ k₀ : ℕ, N ≤ k₀ ∧ ∀ n : ℕ, k₀ ≤ n+1 → 0 < n ∧ Small (T/n) b := by
  obtain ⟨N',h⟩ := eventually_atTop.mp (small_eventually hT hb)
  refine ⟨max N (N'+1),le_max_left _ _,fun n hn => ?_⟩
  have := h n (by have := (le_max_right N (N'+1)).trans hn;omega)
  exact ⟨Nat.cast_pos.mp this.1,this.2⟩

theorem far_bound {l k N u i : ℕ} (hl : 0 < l) (h₁ : l ≤ k) (h₂ : k^(4*(i+1)) ≤ N) (h₃ : N ≤ u) :
    1/(u:ℝ) ≤ grade l^(32*(i+1)) := by
  have e : 32*(i+1) = 8*(4*(i+1)) := by ring
  rw [e,pow_mul,grade_eight,div_pow,one_pow,← Nat.cast_pow]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (pow_pos hl _))
    (Nat.cast_le.mpr (((Nat.pow_le_pow_left h₁ _).trans h₂).trans h₃))

/-- One of the two signs of a difference. -/
def turn (σ : Bool) (x : ℝ) := bif σ then x else -x

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

/-- The constants that do not change along the sequence of contacts. -/
structure Frame (M : SBM L) {Z : Type u} [Fintype Z] (H : Side L Z) (d b D T h₁ C₃ t : ℝ)
    (k₀ : ℕ) : Prop where
  low : 0 < d
  half : d ≤ 1/2
  two : 2 ≤ b
  kernel : ∀ a i, M.kernel a i ∈ Set.Icc d b
  time : 0 < T
  strength : 0 < h₁
  penalty : 0 < C₃
  late : 2*(T*coinCap d b) < bar ((markCost d b+1)*T-(markCost d b+1)*(2*t))
  wide : ∀ κ₀, D < exp κ₀ → 2*(T*coinCap d b) < bar (κ₀-(markCost d b+1)*(2*t))
  cap : 2*(T*coinCap d b) ≤ C₃/2*h₁^2
  sizes : ∀ n : ℕ, k₀ ≤ n+1 → 0 < n ∧ Small ((T+1)/n) b
  density : 0 < t
  room : 2*t ≤ T

variable {M : SBM L} {d b D T h₁ C₃ t : ℝ} {k₀ : ℕ} {I : Type u} [Fintype I] {R : I → Side L Bool}

omit [DecidableEq L] [Nonempty L] in
theorem base_positive {Z : Type u} [Fintype Z] {H : Side L Z} {σ : Bool} {A δ B₀ s : ℝ}
    {a c N : ℕ} [NeZero a] [NeZero c] (hN : upper σ a c = N) (hB : 0 ≤ B₀) (hs : s ≤ 2*t)
    (h : A*grade (lower σ a c)^4*(1+s) < M.entropy a s-M.entropy c s) :
    0 < value M (Side.empty L) H σ A δ N C₃ B₀ (B₀*(2*t)) 0 a c s 0 := by
  have hp : 0 < upper σ a c := by
    cases σ
    · exact Nat.pos_of_ne_zero (NeZero.ne a)
    · exact Nat.pos_of_ne_zero (NeZero.ne c)
  have hp' : (0:ℝ) < N := Nat.cast_pos.mpr (hN ▸ hp)
  rw [value_base,hN,rank,div_self hp'.ne',log_one,mul_zero,bar_zero]
  · linarith only [h]
  · have := mul_le_mul_of_nonneg_left hs hB
    linarith only [this]

/-- A violation of the rate with a large constant produces a contact. -/
theorem Frame.contact (F : Frame M (simultaneous R) d b D T h₁ C₃ t k₀) {σ : Bool}
    (hV : ∀ C : ℝ, 0 < C → ∃ᶠ n : ℕ in atTop, ∃ s : ℝ, |s-t| ≤ t/2 ∧
      C/√n < turn σ (M.entropy n s-M.F s)) (i : ℕ) :
    ∃ c : Contact M (simultaneous R) d b D T h₁ (2*h₁) C₃ (markCost d b),
      (i:ℝ) ≤ c.A ∧ k₀ ≤ c.m+1 ∧ k₀ ≤ c.n+1 ∧
      Contact.Jumps c (c.A*c.q^4*(1+T)+3*(1/((i:ℝ)+1))) ∧
      1/((upper σ (c.m+1) (c.n+1):ℕ):ℝ) ≤ c.q^(32*(i+1)) := by
  have hb₀ : 0 < b := by linarith [F.two]
  have hG := coinCap_pos F.low hb₀
  have hT := F.time
  have hC := F.penalty
  have ht := F.density
  have hB : 0 ≤ markCost d b := by
    have := F.low
    unfold markCost
    positivity
  have hk₀ : 0 < k₀ := by
    by_contra hn
    exact absurd (F.sizes 0 (by omega)).1 (lt_irrefl 0)
  have hg := grade_pos hk₀
  let x := 2*(markCap (simultaneous R)*moment 1+C₃)
  let y := 2*(T*coinCap d b)
  let A := 16+2048/C₃+(|x|+1)^2+(2*y+1)/grade k₀^4+i
  have hy : 0 < y := by unfold y;positivity
  have g₁ : 0 < 2048/C₃ := by positivity
  have g₂ : 0 ≤ (|x|+1)^2 := by positivity
  have g₃ : 0 < (2*y+1)/grade k₀^4 := by positivity
  have g₄ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hA₁ : 16 ≤ A := by unfold A;linarith only [g₁,g₂,g₃,g₄]
  have hA₂ : 2048/C₃ ≤ A := by unfold A;linarith only [g₁,g₂,g₃,g₄]
  have hA₃ : (|x|+1)^2 ≤ A := by unfold A;linarith only [g₁,g₂,g₃,g₄]
  have hA₄ : (2*y+1)/grade k₀^4 ≤ A := by unfold A;linarith only [g₁,g₂,g₃,g₄]
  have hA₅ : (i:ℝ) ≤ A := by unfold A;linarith only [g₁,g₂,g₃,g₄]
  have hA : 0 < A := by linarith only [hA₁]
  let δ := 1/((i:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨k₁,⟨s,hs,hv⟩,hk⟩ := ((hV (A*(2+2*t)) (by positivity)).and_eventually
    (eventually_ge_atTop k₀)).exists
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  have hs' := abs_le.mp hs
  have hs₀ : 0 < s := by linarith only [hs'.1,ht]
  have hs₁ : s ≤ 2*t := by linarith only [hs'.2,ht]
  have hg₁ := grade_pos hk₁
  have he : 0 < A*grade k₁^4 := by positivity
  obtain ⟨N',hN'⟩ := (Metric.tendsto_atTop.mp (M.entropy_limit hs₀)) _ he
  let N₀ := max (max k₁ (k₁^(4*(i+1)))) N'
  have n₁ : k₁ ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have n₂ : k₁^(4*(i+1)) ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
  have n₃ : N' ≤ N₀ := le_max_right _ _
  have hN₀ : 0 < N₀ := hk₁.trans_le n₁
  let N₁ := ⌈(N₀:ℝ)*exp (y/δ)⌉₊
  have n₄ : (N₀:ℝ)*exp (y/δ) ≤ N₁ := Nat.le_ceil _
  have n₅ : N₀ ≤ N₁ := by
    have : (1:ℝ) ≤ exp (y/δ) := one_le_exp (by positivity)
    have h := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) N₀)
    exact Nat.cast_le.mp ((by linarith only [h,n₄] : (N₀:ℝ) ≤ N₁))
  have hN₁ : 0 < N₁ := hN₀.trans_le n₅
  have hN₀' : (0:ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hN₁' : (0:ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hlast : y+rank δ N₁ N₀ ≤ 0 := by
    have h₁ : log ((N₀:ℝ)/N₁) ≤ -(y/δ) := by
      rw [log_le_iff_le_exp (by positivity),exp_neg,div_le_iff₀ hN₁',inv_mul_eq_div,
        le_div_iff₀ (exp_pos _)]
      exact n₄
    have h₂ := mul_le_mul_of_nonneg_left h₁ hδ.le
    have e : δ*-(y/δ) = -y := by field_simp
    rw [e] at h₂
    unfold rank
    linarith only [h₂]
  have S : Scheme M (simultaneous R) d b D T h₁ C₃ A δ ((markCost d b+1)*(2*t)) k₀ k₁ N₀ N₁ :=
    { low := F.low, half := F.half, two := F.two, kernel := F.kernel, time := F.time
      strength := F.strength, penalty := F.penalty, amp := hA₁, amp' := hA₂
      steep := by
        have h₁ : |x|+1 ≤ √A := le_sqrt_of_sq_le hA₃
        have h₂ := le_abs_self x
        change x < √A
        linarith only [h₁,h₂]
      rate := hδ, late := F.late, wide := F.wide, cap := F.cap, sizes := F.sizes
      first := by
        rw [div_le_iff₀ (by positivity)] at hA₄
        change y < _
        linarith only [hA₄]
      last := hlast, order₁ := hk, order₂ := n₁, order₃ := n₅ }
  have hl := hN' N₁ (n₃.trans n₅)
  rw [Real.dist_eq] at hl
  have hl' := abs_lt.mp hl
  have hv' : A*grade k₁^4*(2+2*t) < turn σ (M.entropy k₁ s-M.F s) := by
    apply lt_of_eq_of_lt _ hv
    rw [grade_four]
    ring
  have hw : A*grade k₁^4*(1+s) ≤ A*grade k₁^4*(1+2*t) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs₁]) he.le
  have hsT : s ∈ Set.Ioc 0 T := ⟨hs₀,hs₁.trans F.room⟩
  have : NeZero k₁ := ⟨hk₁.ne'⟩
  have : NeZero N₁ := ⟨hN₁.ne'⟩
  have hB' : 0 ≤ markCost d b+1 := by linarith only [hB]
  cases σ
  · have hbase := base_positive (M := M) (H := simultaneous R) (C₃ := C₃) (σ := false) (A := A)
      (δ := δ) (B₀ := markCost d b+1) (a := N₁) (c := k₁) (N := N₁) rfl hB' hs₁ (by
        change A*grade k₁^4*(1+s) < _
        change _ < -(M.entropy k₁ s-M.F s) at hv'
        linarith only [hv',hw,hl'.1])
    obtain ⟨c,e₁,e₂,e₃,e₄,e₅,e₆,j⟩ := contact_exists S hsT (σ := false) (a₀ := N₁) (c₀ := k₁)
      rfl rfl hbase
    refine ⟨c,hA₅.trans_eq e₁.symm,e₃,e₄,?_,?_⟩
    · rw [e₁]
      exact j
    · rw [e₂]
      exact far_bound (lower_pos false (c.m+1) (c.n+1)) e₅ n₂ e₆
  · have hbase := base_positive (M := M) (H := simultaneous R) (C₃ := C₃) (σ := true) (A := A)
      (δ := δ) (B₀ := markCost d b+1) (a := k₁) (c := N₁) (N := N₁) rfl hB' hs₁ (by
        change A*grade k₁^4*(1+s) < _
        change _ < M.entropy k₁ s-M.F s at hv'
        linarith only [hv',hw,hl'.2])
    obtain ⟨c,e₁,e₂,e₃,e₄,e₅,e₆,j⟩ := contact_exists S hsT (σ := true) (a₀ := k₁) (c₀ := N₁)
      rfl rfl hbase
    refine ⟨c,hA₅.trans_eq e₁.symm,e₃,e₄,?_,?_⟩
    · rw [e₁]
      exact j
    · rw [e₂]
      exact far_bound (lower_pos true (c.m+1) (c.n+1)) e₅ n₂ e₆

end Rate
end Visibility

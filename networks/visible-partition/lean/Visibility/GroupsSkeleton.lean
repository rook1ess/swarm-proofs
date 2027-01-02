module
public import Visibility.GroupsBundle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The induction along the path. Density is gained while marks are used up.
Only the order of the choices and the arithmetic of the path are treated here. -/

namespace Route
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C)

/-- One slot is exchanged for density. The total density is between two levels
on which the canonical laws carry almost the same information. -/
def Exchange (T s θ l : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (K : ℕ) (P : ℕ → ℝ), Monotone P → s+θ < P 0 → P K ≤ T →
    ∃ (A : ℕ → Messages L) (S : Sizes) (μ₀ : ℝ), S.θ = θ ∧ 0 < μ₀ ∧
      (∀ i < K, Coarser (A i) (A (i+1))) ∧
      ∀ μ (hμ : 0 < μ), μ ≤ μ₀ → ∀ i < K, level M π (P (i+1))-level M π (P i) ≤ ε →
        ∀ x ∈ Set.Icc 0 s, ∀ m : ℕ, P i ≤ x+θ+m*μ → x+θ+(m+3)*μ ≤ P (i+1) →
          Kept M π (bundle M π S hμ (A (i+1)) (m+1)) S.z x →
          Kept M π (bundle M π S hμ (A (i+1)) m) S.z (x+l*μ)

/-- The number of slots that fit below a level. -/
def room (P θ μ x : ℝ) : ℕ := ⌊(P-x-θ)/μ⌋₊-2

variable {M π}

theorem room_upper {P θ μ x : ℝ} (hμ : 0 < μ) (h : x+θ+3*μ ≤ P) :
    x+θ+(room P θ μ x+2)*μ ≤ P := by
  have h₀ : 3 ≤ (P-x-θ)/μ := by rw [le_div_iff₀ hμ]; linarith
  have h₁ : 3 ≤ ⌊(P-x-θ)/μ⌋₊ := Nat.le_floor (by exact_mod_cast h₀)
  have h₂ := Nat.floor_le (a := (P-x-θ)/μ) (by linarith)
  have h₃ : ((room P θ μ x:ℕ):ℝ)+2 = ⌊(P-x-θ)/μ⌋₊ := by
    unfold room
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h₃]
  have := mul_le_mul_of_nonneg_right h₂ hμ.le
  rw [div_mul_cancel₀ _ hμ.ne'] at this
  linarith

theorem room_lower {P θ μ x : ℝ} (hμ : 0 < μ) (h : x+θ+3*μ ≤ P) :
    P < x+θ+(room P θ μ x+3)*μ := by
  have h₀ : 3 ≤ (P-x-θ)/μ := by rw [le_div_iff₀ hμ]; linarith
  have h₁ : 3 ≤ ⌊(P-x-θ)/μ⌋₊ := Nat.le_floor (by exact_mod_cast h₀)
  have h₂ := Nat.lt_floor_add_one ((P-x-θ)/μ)
  have h₃ : ((room P θ μ x:ℕ):ℝ)+2 = ⌊(P-x-θ)/μ⌋₊ := by
    unfold room
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have := (div_lt_iff₀ hμ).mp h₂
  rw [← h₃] at this
  linarith

/-- A state with more slots than fit below a lower level. -/
theorem room_le {P θ μ x : ℝ} (hμ : 0 < μ) {m : ℕ} (h : P ≤ x+θ+(m+2)*μ) :
    room P θ μ x ≤ m := by
  have h₁ : (P-x-θ)/μ ≤ ((m+2:ℕ):ℝ) := by
    rw [div_le_iff₀ hμ]
    push_cast
    linarith
  have h₂ : ⌊(P-x-θ)/μ⌋₊ ≤ m+2 := Nat.floor_le_of_le h₁
  unfold room
  omega

section level
variable (M π)

theorem level_mono {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : level M π s ≤ level M π t := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact Side.average_mono _ (M.left_increasing hs h)

theorem level_nonneg (t : ℝ) : 0 ≤ level M π t := Side.average_nonneg _ _

theorem level_le (t : ℝ) : level M π t ≤ Tails.girth (Side.classNoise π) :=
  Side.average_le _ (Tails.cost_girth _) _

end level

/-- What is needed besides the exchange: the start, and that fewer observations
and fewer edges cost less. -/
structure Rules (M : SBM L) (π : Grouping L C) : Prop where
  start : ∀ (S : Sizes) {μ : ℝ} (hμ : 0 < μ) (A : Messages L) (m : ℕ),
    Kept M π (bundle M π S hμ A m) S.z 0
  fewer : ∀ (S : Sizes) {μ : ℝ} (hμ : 0 < μ) (A B : Messages L) (m k : ℕ) (x : ℝ), 0 ≤ x →
    Coarser A B → m ≤ k → Kept M π (bundle M π S hμ B k) S.z x →
      Kept M π (bundle M π S hμ A m) S.z x
  less : ∀ (S : Sizes) {μ : ℝ} (hμ : 0 < μ) (A : Messages L) (m : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y →
    Kept M π (bundle M π S hμ A m) S.z y → Kept M π (bundle M π S hμ A m) S.z x

/-- Within one interval of levels. -/
theorem interval (H : Rules M π) {S : Sizes} {A : Messages L} {μ : ℝ} (hμ : 0 < μ)
    {s θ l P Q : ℝ} (hl : 0 < l) (hP : s+θ < P)
    (h : ∀ x ∈ Set.Icc 0 s, ∀ m : ℕ, P ≤ x+θ+m*μ → x+θ+(m+3)*μ ≤ Q →
      Kept M π (bundle M π S hμ A (m+1)) S.z x → Kept M π (bundle M π S hμ A m) S.z (x+l*μ))
    (hl₁ : l < 1) {x : ℝ} (hx : x ∈ Set.Icc 0 s) {m : ℕ} (hm : x+θ+(m+2)*μ ≤ Q)
    (hm' : Q ≤ x+θ+(m+3)*μ) (hk : Kept M π (bundle M π S hμ A m) S.z x) (p : ℕ)
    (hp : (p*(1-l)+4)*μ ≤ Q-P) :
    ∃ y ∈ Set.Icc 0 s, ∃ k : ℕ, (y = s ∨ x+p*(l*μ) ≤ y ∧ Q-(p*(1-l)+3)*μ ≤ y+θ+k*μ) ∧
      P ≤ y+θ+(k+2)*μ ∧ y+θ+(k+2)*μ ≤ Q ∧ Kept M π (bundle M π S hμ A k) S.z y := by
  induction p with
  | zero =>
    refine ⟨x,hx,m,.inr ⟨by simp,by push_cast; linarith⟩,?_,hm,hk⟩
    push_cast at hp
    linarith
  | succ p ih =>
    have hl' : 0 < 1-l := by linarith
    have hp' : (p*(1-l)+4)*μ ≤ Q-P := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hμ.le) hp
      push_cast
      linarith
    obtain ⟨y,hy,k,hc,h₁,h₂,hk'⟩ := ih hp'
    rcases hc with rfl | ⟨hc,hc'⟩
    · exact ⟨y,hy,k,.inl rfl,h₁,h₂,hk'⟩
    have hk₀ : k ≠ 0 := by
      rintro rfl
      push_cast at hc'
      have := hy.2
      nlinarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    push_cast at hc' h₁ h₂ hp ⊢
    have h₃ : P ≤ y+θ+j*μ := by nlinarith
    have hlμ : 0 < l*μ := mul_pos hl hμ
    have h₄ := h y hy j h₃ (by linarith) hk'
    rcases le_total (y+l*μ) s with h₅ | h₅
    · refine ⟨y+l*μ,⟨by linarith [hy.1],h₅⟩,j,.inr ⟨by linarith,by linarith⟩,
        by linarith,?_,h₄⟩
      have : l*μ ≤ 1*μ := mul_le_mul_of_nonneg_right hl₁.le hμ.le
      linarith
    · refine ⟨s,⟨hx.1.trans hx.2,le_rfl⟩,j,.inl rfl,by linarith [hy.2],?_,
        H.less S hμ A j s _ (hx.1.trans hx.2) h₅ h₄⟩
      have : l*μ ≤ 1*μ := mul_le_mul_of_nonneg_right hl₁.le hμ.le
      linarith

open scoped Classical in
/-- The intervals above a level on which the information hardly changes. -/
def calm (J : ℕ → ℝ) (ε : ℝ) (K i : ℕ) : ℕ :=
  ((Finset.Ico i K).filter fun k => J (k+1)-J k ≤ ε).card

theorem calm_succ {J : ℕ → ℝ} {ε : ℝ} {K i : ℕ} (hi : i < K) (h : J (i+1)-J i ≤ ε) :
    calm J ε K i = calm J ε K (i+1)+1 := by
  classical
  unfold calm
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hi,Finset.filter_insert,ite_eq_left h,
    Finset.card_insert_of_notMem (by simp)]

theorem calm_skip {J : ℕ → ℝ} {ε : ℝ} {K i : ℕ} (hi : i < K) (h : ¬ J (i+1)-J i ≤ ε) :
    calm J ε K i = calm J ε K (i+1) := by
  classical
  unfold calm
  rw [← Finset.insert_Ico_add_one_left_eq_Ico hi,Finset.filter_insert,ite_eq_right h]

/-- Most intervals are calm. -/
theorem calm_many {J : ℕ → ℝ} {ε c : ℝ} (hε : 0 < ε) (hJ : Monotone J) (h₀ : 0 ≤ J 0) {K : ℕ}
    (h₁ : J K ≤ c) (hK : 2*c ≤ K*ε) : (K:ℝ)/2 ≤ calm J ε K 0 := by
  classical
  have hs : ∑ k ∈ Finset.range K, (J (k+1)-J k) = J K-J 0 := Finset.sum_range_sub J K
  have hb : ∑ k ∈ (Finset.range K).filter (fun k => ¬ J (k+1)-J k ≤ ε), ε ≤
      ∑ k ∈ Finset.range K, (J (k+1)-J k) := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun k _ _ => sub_nonneg.mpr (hJ (Nat.le_succ k)))
    exact (not_le.mp (Finset.mem_filter.mp hk).2).le
  rw [Finset.sum_const,nsmul_eq_mul,hs] at hb
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range K)
    (fun k => J (k+1)-J k ≤ ε)
  rw [Finset.card_range] at hc
  have he : calm J ε K 0 = ((Finset.range K).filter fun k => J (k+1)-J k ≤ ε).card := by
    unfold calm
    rw [Finset.range_eq_Ico]
  rw [he]
  have hc' : (((Finset.range K).filter fun k => J (k+1)-J k ≤ ε).card:ℝ)+
      ((Finset.range K).filter fun k => ¬ J (k+1)-J k ≤ ε).card = K := by exact_mod_cast hc
  have h₂ : (((Finset.range K).filter fun k => ¬ J (k+1)-J k ≤ ε).card:ℝ)*ε ≤ K/2*ε := by
    linarith
  have h₃ := le_of_mul_le_mul_right h₂ hε
  linarith

/-- The path reaches the density `s`. -/
theorem reach (H : Rules M π) {T T₀ s θ l : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hT₀ : s+θ < T₀)
    (hT : T₀ < T) (hl : l ∈ Set.Ioo (0:ℝ) 1) (hr : s ≤ (T-T₀)*l/(4*(1-l)))
    (hE : Exchange M π T s θ l) :
    ∃ (S : Sizes) (μ : ℝ) (hμ : 0 < μ) (A : Messages L) (m : ℕ),
      Kept M π (bundle M π S hμ A m) S.z s := by
  obtain ⟨ε,hε,hE⟩ := hE
  have hl₀ := hl.1
  have hl₁ : 0 < 1-l := by linarith [hl.2]
  let c := Tails.girth (Side.classNoise π)
  have hc : 0 < c := Tails.girth_pos _
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (2*c/ε)
  let K := K₀+1
  have hK : 0 < (K:ℝ) := by positivity
  have hK₁ : 2*c ≤ K*ε := by
    rw [div_lt_iff₀ hε] at hK₀
    have : (K:ℝ) = K₀+1 := by simp [K]
    rw [this]
    linarith
  let w := (T-T₀)/K
  have hw : 0 < w := div_pos (by linarith) hK
  let P : ℕ → ℝ := fun i => T₀+i*w
  have hP : Monotone P := fun i j h => by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this hw.le)
  have hP₀ : P 0 = T₀ := by simp [P]
  have hPK : P K = T := by simp only [P,w]; field_simp; ring
  have hPs (i : ℕ) : P (i+1)-P i = w := by simp only [P]; push_cast; ring
  have hPl (i : ℕ) : T₀ ≤ P i := hP₀ ▸ hP (Nat.zero_le i)
  obtain ⟨A,S,μ₀,hSθ,hμ₀,hA,h⟩ := hE K P hP (by rw [hP₀]; exact hT₀) hPK.le
  let μ := min μ₀ (min (w/10) ((T₀-s-θ)/3))
  have hμ : 0 < μ := lt_min hμ₀ (lt_min (by positivity) (by linarith))
  have hμ₁ : μ ≤ μ₀ := min_le_left _ _
  have hμ₂ : 10*μ ≤ w := by
    have : μ ≤ w/10 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hμ₃ : 3*μ ≤ T₀-s-θ := by
    have : μ ≤ (T₀-s-θ)/3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let J := fun i => level M π (P i)
  have hpos (i : ℕ) : 0 < P i := by linarith [hPl i]
  have hJ : Monotone J := fun i j h => level_mono M π (hpos i) (hP h)
  let g := w/2*(l/(1-l))
  have hg : 0 < g := by positivity
  have main (j : ℕ) (hj : j ≤ K) : ∃ x ∈ Set.Icc 0 s, min s (calm J ε K (K-j)*g) ≤ x ∧
      Kept M π (bundle M π S hμ (A (K-j)) (room (P (K-j)) θ μ x)) S.z x := by
    induction j with
    | zero =>
      refine ⟨0,⟨le_rfl,hs.le⟩,?_,H.start S hμ _ _⟩
      simp [calm]
    | succ j ih =>
      obtain ⟨x,hx,hx',hk⟩ := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, K-(j+1) = i := ⟨_,rfl⟩
      have hi' : K-j = i+1 := by omega
      have hiK : i < K := by omega
      rw [hi'] at hx' hk
      rw [hi]
      have hroom : x+θ+3*μ ≤ P (i+1) := by linarith [hPl (i+1),hx.2]
      have u₁ := room_upper hμ hroom
      have u₂ := room_lower hμ hroom
      by_cases hgood : J (i+1)-J i ≤ ε
      · let p := ⌊(w/μ-4)/(1-l)⌋₊
        have hq : 0 ≤ (w/μ-4)/(1-l) := by
          refine div_nonneg ?_ hl₁.le
          rw [sub_nonneg,le_div_iff₀ hμ]
          linarith
        have hp : (p*(1-l)+4)*μ ≤ P (i+1)-P i := by
          rw [hPs]
          have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le hq) hl₁.le
          rw [div_mul_cancel₀ _ hl₁.ne'] at h₁
          have h₂ := mul_le_mul_of_nonneg_right (add_le_add h₁ (le_refl (4:ℝ))) hμ.le
          rw [sub_add_cancel,div_mul_cancel₀ _ hμ.ne'] at h₂
          exact h₂
        obtain ⟨y,hy,k,hyc,h₁,_,hk'⟩ := interval H hμ hl₀ (P := P i) (Q := P (i+1))
          (hT₀.trans_le (hPl i)) (h μ hμ hμ₁ i hiK hgood) hl.2 hx u₁ u₂.le hk p hp
        refine ⟨y,hy,?_,H.fewer S hμ _ _ _ _ y hy.1 (hA i hiK) (room_le hμ h₁) hk'⟩
        rw [calm_succ hiK hgood]
        rcases hyc with rfl | ⟨hyc,_⟩
        · exact min_le_left _ _
        have hgain : g ≤ p*(l*μ) := by
          have h₂ := Nat.lt_floor_add_one ((w/μ-4)/(1-l))
          have h₃ : (w/μ-4)/(1-l)-1 ≤ p := by linarith
          have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_pos hl₀ hμ).le
          refine le_trans ?_ h₄
          have e : ((w/μ-4)/(1-l)-1)*(l*μ) = (w-4*μ-(1-l)*μ)*(l/(1-l)) := by
            field_simp
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
        push_cast
        rw [add_mul,one_mul]
        rcases min_le_iff.mp hx' with h₂ | h₂
        · exact (min_le_left _ _).trans (by linarith [mul_pos hl₀ hμ,Nat.cast_nonneg (α := ℝ) p])
        · exact (min_le_right _ _).trans (by linarith)
      · refine ⟨x,hx,by rwa [calm_skip hiK hgood],
          H.fewer S hμ _ _ _ _ x hx.1 (hA i hiK) (room_le hμ ?_) hk⟩
        have := hPs i
        linarith
  obtain ⟨x,hx,hx',hk⟩ := main K le_rfl
  rw [Nat.sub_self] at hx' hk
  have hm := calm_many hε hJ (level_nonneg M π _) (K := K) (level_le M π _) hK₁
  have hfin : s ≤ calm J ε K 0*g := by
    refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm hg.le))
    simp only [g,w]
    field_simp
    ring
  rw [min_eq_left hfin] at hx'
  have : x = s := le_antisymm hx.2 hx'
  exact ⟨S,μ,hμ,_,_,this ▸ hk⟩

end Route
end Visibility

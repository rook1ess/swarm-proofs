module
public import Visibility.RateRefine
public import Visibility.UniformPosterior
public import Visibility.AdjustedIncrement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Remove one vertex. The mean over the vertices of a function of the message and of
the empirical law is the value of the recursion for the network without that
vertex, with an error that is small relative to the hidden mean square.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L} {π : Grouping L C}
  {d b ρ K : ℝ}

/-- Bounds on the parameters of the model. -/
structure Margins (M : SBM L) (d b ρ : ℝ) : Prop where
  low : 0 < d
  order : d ≤ b
  high : 1 ≤ b
  kernel : ∀ a i, M.kernel a i ∈ Set.Icc d b
  floor : 0 < ρ
  prior : ∀ a, ρ ≤ M.prior.weight a

theorem margins (M : SBM L) : ∃ d b ρ : ℝ, Margins M d b ρ := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨ρ,hp,hρ⟩ := Side.one_site_floor M
  obtain ⟨a⟩ : Nonempty L := M.inhabited
  exact ⟨d,b,ρ,hd,(hw a a).1.trans (hw a a).2,hb,hw,hp,hρ⟩

variable [DecidableEq L] {n : ℕ} [NeZero n] {Y : Type v} [Fintype Y]

/-- The mean over the old network and then over the star of a new vertex. -/
def grown (V : Side L Y) (M : SBM L) (s : ℝ)
    (F : FiniteLaw (Labels n L) → FiniteLaw (Labels (n+1) L) → ℝ) : ℝ :=
  V.fullEval M s fun Q => V.receive M s (F Q) Q

omit [DecidableEq L] [NeZero n] in
theorem receive_const (V : Side L Y) (s r : ℝ) (Q : FiniteLaw (Labels n L)) :
    V.receive M s (fun _ => r) Q = r := by
  simp only [Side.receive,SBM.inspectTest,condition,expect_const]

omit [DecidableEq L] [NeZero n] in
theorem receive_add (V : Side L Y) (s : ℝ) (F G : Eval (Labels (n+1) L))
    (Q : FiniteLaw (Labels n L)) : V.receive M s (fun P => F P+G P) Q =
      V.receive M s F Q+V.receive M s G Q := by
  simp only [Side.receive,SBM.inspectTest,condition,expect_add]

omit [DecidableEq L] [NeZero n] in
theorem grown_mono (V : Side L Y) (s : ℝ)
    {F G : FiniteLaw (Labels n L) → FiniteLaw (Labels (n+1) L) → ℝ} (h : ∀ Q P, F Q P ≤ G Q P) :
    grown V M s F ≤ grown V M s G :=
  V.full_mono M s fun Q => V.receive_mono M s (h Q) Q

omit [DecidableEq L] [NeZero n] in
theorem grown_add (V : Side L Y) (s : ℝ)
    (F G : FiniteLaw (Labels n L) → FiniteLaw (Labels (n+1) L) → ℝ) :
    grown V M s (fun Q P => F Q P+G Q P) = grown V M s F+grown V M s G := by
  unfold grown
  simp only [receive_add]
  exact V.full_add M s _ _

omit [DecidableEq L] [NeZero n] in
theorem grown_mul (V : Side L Y) (s r : ℝ)
    (F : FiniteLaw (Labels n L) → FiniteLaw (Labels (n+1) L) → ℝ) :
    grown V M s (fun Q P => r*F Q P) = r*grown V M s F := by
  unfold grown
  have h (Q : FiniteLaw (Labels n L)) := V.receive_mul M s r (F Q) Q
  simp only [h]
  exact V.full_mul M s _ _

omit [DecidableEq L] [NeZero n] in
theorem grown_left (V : Side L Y) (s : ℝ) (F : FiniteLaw (Labels n L) → ℝ) :
    grown V M s (fun Q _ => F Q) = V.fullEval M s F := by
  unfold grown
  simp only [receive_const]

omit [DecidableEq L] in
theorem grown_right (V : Side L Y) {t : ℝ} (sm : Astra.Binary.Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (F : FiniteLaw (Labels (n+1) L) → ℝ) :
    grown V M (oldDensity n t) (fun _ P => F P) = V.fullEval M t F :=
  (V.full_split M sm hu F).symm

omit [DecidableEq L] [NeZero n] in
theorem full_close (V : Side L Y) (t : ℝ) {F G H : Eval (Labels n L)}
    (h : ∀ P, |F P-G P| ≤ H P) : |V.fullEval M t F-V.fullEval M t G| ≤ V.fullEval M t H := by
  rw [abs_sub_le_iff,← V.full_sub M t,← V.full_sub M t]
  exact ⟨V.full_mono M t fun P => (le_abs_self _).trans (h P),
    V.full_mono M t fun P => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h P))⟩

omit [DecidableEq L] [NeZero n] in
theorem receive_close (V : Side L Y) (s : ℝ) {F G H : Eval (Labels (n+1) L)}
    (Q : FiniteLaw (Labels n L)) (h : ∀ P, |F P-G P| ≤ H P) :
    |V.receive M s F Q-V.receive M s G Q| ≤ V.receive M s H Q := by
  rw [abs_sub_le_iff,← V.receive_sub M s,← V.receive_sub M s]
  exact ⟨V.receive_mono M s (fun P => (le_abs_self _).trans (h P)) Q,
    V.receive_mono M s (fun P => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (h P))) Q⟩

omit [DecidableEq L] [NeZero n] in
theorem grown_close (V : Side L Y) (s : ℝ)
    {F G H : FiniteLaw (Labels n L) → FiniteLaw (Labels (n+1) L) → ℝ}
    (h : ∀ Q P, |F Q P-G Q P| ≤ H Q P) :
    |grown V M s F-grown V M s G| ≤ grown V M s H :=
  full_close V s fun Q => receive_close V s Q (h Q)

/-! ### The moves of the old vertices -/

theorem emp_mean (Q : FiniteLaw (Labels n L)) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(emp Q).toMeasure = (uniform (Fin n)).expect fun i => f (SBM.vertex i Q) :=
  empirical_eval (uniform (Fin n)) (labelsAt n) Q hf

/-- Mean square move of the old messages. -/
def shiftSq (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) : ℝ :=
  (uniform (Fin n)).expect fun i => distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)^2

def gapSize (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) : ℝ :=
  shiftSq Q P+1/((n:ℝ)+1)

theorem shiftSq_nonneg (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    0 ≤ shiftSq Q P := expect_nonneg _ fun _ => sq_nonneg _

theorem shiftSq_le (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    shiftSq Q P ≤ 4 := by
  have h := expect_mono (uniform (Fin n)) (fun i =>
    pow_le_pow_left₀ (dist_nonneg' (SBM.vertex i.succ P) (SBM.vertex i Q))
      (distance_le_two _ _) 2)
  rw [expect_const] at h
  exact h.trans (by norm_num)

theorem gapSize_pos (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    0 < gapSize Q P := add_pos_of_nonneg_of_pos (shiftSq_nonneg Q P) (by positivity)

theorem shift_coords (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    shiftSq Q P ≤ Fintype.card L*∑ l, Side.shiftCoord l Q P := by
  unfold Side.shiftCoord
  rw [← expect_fintype_sum,← expect_mul_left]
  exact expect_mono _ fun i =>
    abs_sum_bound (fun l => Side.recoil Q (indic (labelsAt n i) l) P)

theorem shift_budget (V : Side L Y) (hM : Margins M d b ρ) {s : ℝ}
    (sm : Astra.Binary.Small (s/n) b) (hs : 0 ≤ s) (Q : FiniteLaw (Labels n L)) :
    V.receive M s (shiftSq Q) Q ≤
      ((Fintype.card L:ℝ)^2*Side.coordScale s b d ρ)*Side.postBudget M s b Q := by
  apply (V.receive_mono M s (shift_coords Q) Q).trans
  have h₁ : V.receive M s (fun P => ∑ l, Side.shiftCoord l Q P) Q =
      ∑ l, V.receive M s (Side.shiftCoord l Q) Q := by
    simp only [Side.receive,inspectTest,condition,expect_fintype_sum]
  rw [V.receive_mul,h₁]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    V.coord_bound M sm hs hM.high hM.low hM.floor hM.kernel hM.prior Q l)
    (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

omit [NeZero n] in
theorem burden_nonneg [NeZero n] (P : FiniteLaw (Labels n L)) : 0 ≤ Side.burden P := by
  unfold Side.burden dependence
  exact expect_nonneg _ fun _ => expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dependence_nonneg (V : Side L Y) (t : ℝ) : 0 ≤ V.meanDependence M t n := by
  have h := V.full_mono M (n := n) t (F := fun _ => 0) (G := Side.burden) burden_nonneg
  rwa [V.full_const] at h

def moveCap (L : Type u) [Fintype L] (d b ρ s : ℝ) : ℝ :=
  (Fintype.card L:ℝ)^2*Side.coordScale s b d ρ

omit [DecidableEq L] in
theorem moveCap_nonneg (hM : Margins M d b ρ) (s : ℝ) : 0 ≤ moveCap L d b ρ s := by
  have hb : 0 < b := zero_lt_one.trans_le hM.high
  have hd := hM.low
  have hρ := hM.floor
  unfold moveCap Side.coordScale
  positivity

omit [DecidableEq L] in
theorem cap_uniform (hM : Margins M d b ρ) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0:ℝ) T,
      (1+moveCap L d b ρ s)*Side.cavityCap M s b ρ 1 1+1 ≤ B := by
  have hc : Continuous fun s => (1+moveCap L d b ρ s)*Side.cavityCap M s b ρ 1 1+1 := by
    have h (t : ℝ) : ρ*Real.exp (-(t*b)) ≠ 0 := (mul_pos hM.floor (Real.exp_pos _)).ne'
    have h' (t : ℝ) : (ρ*Real.exp (-(t*b)))^2 ≠ 0 := pow_ne_zero _ (h t)
    unfold moveCap Side.cavityCap Side.burdenCap Side.diagonalCost listScale scaleSum
      Side.coordScale
    fun_prop (disch := first | exact h | exact h' | (intro x; positivity) | positivity)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0:ℝ) T) hc.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun s hs => (hB ⟨s,hs,rfl⟩).trans (le_max_right _ _)⟩

/-- All errors of one removal, for a given size. -/
theorem removal_bound (hM : Margins M d b ρ) {t : ℝ} (ht : 0 < t)
    (sm : Astra.Binary.Small (oldDensity n t/n) b) (hr : 0 < oldDensity n t) (V : Side L Y)
    {B : ℝ} (hB : (1+moveCap L d b ρ (oldDensity n t))*
      Side.cavityCap M (oldDensity n t) b ρ 1 1+1 ≤ B) :
    V.fullEval M (n := n) (oldDensity n t) (Side.postBudget M (oldDensity n t) b) ≤
        B*(1/n+V.meanDependence M t (n+1)) ∧
      grown V M (n := n) (oldDensity n t) gapSize ≤ B*(1/n+V.meanDependence M t (n+1)) := by
  let s := oldDensity n t
  let D := V.meanDependence M t (n+1)
  let c := Side.cavityCap M s b ρ 1 1
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hD : 0 ≤ D := dependence_nonneg V t
  have hx : 0 ≤ 1/(n:ℝ)+D := by positivity
  have h₁ : V.fullEval M (n := n) s (Side.postBudget M s b) ≤ c*(1/n+D) :=
    (V.full_post_budget M ht sm hM.low hM.floor hM.kernel hM.prior).trans
      (Side.cap_bound M hM.floor hD)
  have he : 0 ≤ moveCap L d b ρ s := moveCap_nonneg hM s
  have hc : 0 ≤ c := Side.cap_nonneg M hM.floor zero_le_one
  constructor
  · apply h₁.trans (mul_le_mul_of_nonneg_right _ hx)
    apply le_trans _ hB
    change c ≤ (1+moveCap L d b ρ s)*c+1
    linarith only [mul_nonneg he hc]
  · have h₂ : grown V M (n := n) s (fun Q P => shiftSq Q P) ≤ moveCap L d b ρ s*(c*(1/n+D)) := by
      apply (V.full_mono M s (shift_budget V hM sm hr.le)).trans
      rw [V.full_mul]
      exact mul_le_mul_of_nonneg_left h₁ he
    have h₃ : grown V M (n := n) s gapSize =
        grown V M (n := n) s (fun Q P => shiftSq Q P)+1/((n:ℝ)+1) := by
      have h := grown_add (M := M) (n := n) V s (fun Q P => shiftSq Q P) fun _ _ => 1/((n:ℝ)+1)
      have hk := grown_left (M := M) (n := n) V s fun _ => 1/((n:ℝ)+1)
      rw [V.full_const] at hk
      rw [hk] at h
      exact h
    have h₄ : 1/((n:ℝ)+1) ≤ 1/n+D :=
      (one_div_le_one_div_of_le hn (by linarith)).trans (le_add_of_nonneg_right hD)
    rw [h₃]
    calc
      _ ≤ moveCap L d b ρ s*(c*(1/n+D))+(1/n+D) := add_le_add h₂ h₄
      _ ≤ ((1+moveCap L d b ρ s)*c+1)*(1/n+D) := by linarith only [mul_nonneg hc hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right hB hx

omit [NeZero n] in
/-- All errors of one removal, uniformly in the density and the channel. -/
theorem removal_errors (hM : Margins M d b ρ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc (0:ℝ) T,
      Astra.Binary.Small (oldDensity n t/n) b ∧ 0 < oldDensity n t ∧ oldDensity n t ≤ T ∧
      ∀ {Y : Type v} [Fintype Y] (V : Side L Y),
        V.fullEval M (n := n) (oldDensity n t) (Side.postBudget M (oldDensity n t) b) ≤
          B*(1/n+V.meanDependence M t (n+1)) ∧
        grown V M (n := n) (oldDensity n t) gapSize ≤ B*(1/n+V.meanDependence M t (n+1)) := by
  obtain ⟨B,hB₀,hB⟩ := cap_uniform hM T
  refine ⟨B,hB₀,?_⟩
  filter_upwards [small_eventually hT hM.high] with n hsm _ t ht
  have hr := old_pos ht.1 hsm.1
  have hst : oldDensity n t ≤ T := (old_lt ht.1 n).le.trans ht.2
  have sm := hsm.2.reduce (div_pos hr hsm.1) (div_le_div_of_nonneg_right hst hsm.1.le)
  exact ⟨sm,hr,hst,fun V => removal_bound hM ht.1 sm hr V (hB _ ⟨hr.le,hst⟩)⟩

/-- The hidden mean square before and after the new vertex. -/
theorem inner_shift (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    inner₂ M π (emp Q) ≤ 4*inner₂ M π (emp P)+8*shiftSq Q P := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold inner₂
  rw [emp_mean Q (f := fun u => rough M π u^2) ((rough_cont M π).pow 2),
    emp_mean P (f := fun u => rough M π u^2) ((rough_cont M π).pow 2)]
  have h₁ (i : Fin n) : rough M π (SBM.vertex i Q)^2 ≤ 2*rough M π (SBM.vertex i.succ P)^2+
      8*distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)^2 := by
    have h := rough_shift M π (SBM.vertex i Q) (SBM.vertex i.succ P)
    rw [dist_comm'] at h
    have h₀ := rough_nonneg M π (SBM.vertex i Q)
    have h₂ := pow_le_pow_left₀ h₀ h 2
    nlinarith only [h₂,sq_nonneg (rough M π (SBM.vertex i.succ P)-
      2*distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q))]
  have h₂ := expect_mono (uniform (Fin n)) h₁
  rw [expect_add,expect_mul_left,expect_mul_left] at h₂
  apply h₂.trans
  apply add_le_add _ le_rfl
  have h₃ : (uniform (Fin n)).expect (fun i => rough M π (SBM.vertex i.succ P)^2) ≤
      2*(uniform (Fin (n+1))).expect fun i => rough M π (SBM.vertex i P)^2 := by
    simp only [expect_uniform,Fintype.card_fin,Nat.cast_succ]
    rw [Fin.sum_univ_succ]
    have hs : 0 ≤ ∑ i : Fin n, rough M π (SBM.vertex i.succ P)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    have h₀ := mul_nonneg (sq_nonneg (rough M π (SBM.vertex 0 P))) (by linarith : 0 ≤ (n:ℝ))
    nlinarith only [hs,hn,h₀,mul_nonneg hs (sub_nonneg.mpr hn)]
  linarith

end Inside
end Visibility

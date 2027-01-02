module
public import Visibility.RateSettle
public import Visibility.RateGoals

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Networks with better and better bounds form a sequence in which every error is
negligible against the hidden size. Such a sequence does not exist.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {a : Law L} {d b ρ s T : ℝ}

/-- The first tests of a sequence. -/
def firstTests (g : ℕ → C(Msg L,ℝ)) (i : ℕ) : Finset C(Msg L,ℝ) := by
  classical exact (Finset.range (i+1)).image g

omit [DecidableEq L] [Nonempty L] in
theorem firstTests_mem (g : ℕ → C(Msg L,ℝ)) {i j : ℕ} (h : j ≤ i) : g j ∈ firstTests g i := by
  classical
  unfold firstTests
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩

/-- One network of the sequence: the dependence, the size and the density of the
marks are small against the hidden size, and the law is mostly near `a`. -/
structure Stage (M : SBM L) (π : Grouping L C) (a : Law L) (s : ℝ) (g : ℕ → C(Msg L,ℝ))
    (i : ℕ) where
  N : ℕ
  pos : 0 < N
  large : i ≤ N
  Y : Type v
  [fin : Fintype Y]
  W : Side L Y
  coarse : W.Coarse π
  δ : ℝ
  thin : δ ∈ Set.Ioo (0:ℝ) 1
  t : ℝ
  range : t ∈ Set.Ioc (0:ℝ) s
  β : ℝ
  nonneg : 0 ≤ β
  small : (W.append (gate (noisy : Side L L) thin)).meanDependence M t (N+1)+
      (1/((N+1:ℕ):ℝ)+δ) < 1/(((i:ℝ)+1)*(1+β))*
    (W.append (gate (noisy : Side L L) thin)).fullEval M (n := N+1) t fun P => inner₂ M π (emp P)
  near : (W.append (gate (noisy : Side L L) thin)).fullEval M (n := N+1) t
    (hit fun P => ¬Near M π a (firstTests g i) (1/((i:ℝ)+1)) (emp P)) ≤ β/((N+1:ℕ):ℝ)

attribute [instance] Stage.fin

/-- The networks as a sequence. -/
def Stage.chain {g : ℕ → C(Msg L,ℝ)} (S : ∀ i, Stage.{u,v} M π a s g i) : Chain.{u,v} π s where
  N i := (S i).N
  pos i := (S i).pos
  large := tendsto_atTop_mono (fun i => (S i).large) tendsto_id
  Y i := (S i).Y
  W i := (S i).W
  coarse i := (S i).coarse
  δ i := (S i).δ
  thin i := (S i).thin
  t i := (S i).t
  range i := (S i).range

/-- An explicit rate gives a negligible sequence. -/
theorem negl_rate {A f : ℕ → ℝ} {K : ℝ} (hA : ∀ i, 0 ≤ A i)
    (h : ∀ i, |f i| ≤ K/((i:ℝ)+1)*A i) : Negl A f := by
  intro ε hε
  have h₁ : Tendsto (fun i : ℕ => K/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h₁.eventually_lt_const hε] with i hi
  exact (h i).trans (mul_le_mul_of_nonneg_right hi.le (hA i))

section errors
variable {g : ℕ → C(Msg L,ℝ)} (S : ∀ i, Stage.{u,v} M π a s g i)

theorem Stage.size_pos (i : ℕ) : 0 < (Stage.chain S).A M i := by
  have h := (S i).small
  have h₁ : 0 ≤ ((S i).W.append (gate (noisy : Side L L) (S i).thin)).meanDependence M (S i).t
      ((S i).N+1) := (full_meanfn _ M _).nonneg burden_nonneg
  have h₂ := (S i).thin.1
  have h₃ : 0 < 1/(((S i).N+1:ℕ):ℝ) := by positivity
  have h₄ := (S i).nonneg
  have h₅ : 0 < 1/(((i:ℝ)+1)*(1+(S i).β)) := by positivity
  have h₆ : 0 < 1/(((i:ℝ)+1)*(1+(S i).β))*((S i).W.append (gate (noisy : Side L L)
      (S i).thin)).fullEval M (n := (S i).N+1) (S i).t fun P => inner₂ M π (emp P) := by linarith
  exact (mul_pos_iff_of_pos_left h₅).mp h₆

/-- All errors of one network against its hidden size. -/
theorem Stage.costs (i : ℕ) :
    (Stage.chain S).A M i*(1/((i:ℝ)+1)) ≥ ((Stage.chain S).V i).meanDependence M
        ((Stage.chain S).t i) ((Stage.chain S).N i+1) ∧
      (Stage.chain S).A M i*(1/((i:ℝ)+1)) ≥ (Stage.chain S).δ i ∧
      (Stage.chain S).A M i*(1/((i:ℝ)+1)) ≥ 1/(((Stage.chain S).N i+1:ℕ):ℝ) ∧
      (Stage.chain S).A M i*(1/((i:ℝ)+1)) ≥ (S i).β/(((Stage.chain S).N i+1:ℕ):ℝ) := by
  have hA := Stage.size_pos S i
  have h := (S i).small
  have h₁ : 0 ≤ ((S i).W.append (gate (noisy : Side L L) (S i).thin)).meanDependence M (S i).t
      ((S i).N+1) := (full_meanfn _ M _).nonneg burden_nonneg
  have h₂ := (S i).thin.1
  have h₃ : 0 < 1/(((S i).N+1:ℕ):ℝ) := by positivity
  have h₄ := (S i).nonneg
  let D := ((S i).W.append (gate (noisy : Side L L) (S i).thin)).meanDependence M (S i).t
      ((S i).N+1)
  let A := (Stage.chain S).A M i
  let m := 1/(((S i).N+1:ℕ):ℝ)
  have h₅ : D+(m+(S i).δ) < 1/(((i:ℝ)+1)*(1+(S i).β))*A := h
  have h₆ : 1/(((i:ℝ)+1)*(1+(S i).β))*A*(1+(S i).β) = A*(1/((i:ℝ)+1)) := by
    field_simp
  have h₇ : (D+(m+(S i).δ))*(1+(S i).β) ≤ A*(1/((i:ℝ)+1)) := by
    rw [← h₆]
    exact mul_le_mul_of_nonneg_right h₅.le (by linarith)
  have h₈ : D+(m+(S i).δ) ≤ A*(1/((i:ℝ)+1)) := by
    refine le_trans ?_ h₇
    have : 0 ≤ D+(m+(S i).δ) := by
      have : 0 < m := h₃
      have : 0 ≤ D := h₁
      linarith
    nlinarith
  have h₉ : (S i).β/(((S i).N+1:ℕ):ℝ) ≤ A*(1/((i:ℝ)+1)) := by
    refine le_trans ?_ h₇
    have e : (S i).β/(((S i).N+1:ℕ):ℝ) = m*(S i).β := by
      unfold m
      ring
    rw [e]
    have hm : 0 < m := h₃
    have hD : 0 ≤ D := h₁
    have h₁₀ : 0 ≤ (D+(S i).δ)*(1+(S i).β) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hm : 0 < m := h₃
  have hD : 0 ≤ D := h₁
  refine ⟨?_,?_,?_,h₉⟩
  · change D ≤ A*(1/((i:ℝ)+1))
    linarith
  · change (S i).δ ≤ A*(1/((i:ℝ)+1))
    linarith
  · change m ≤ A*(1/((i:ℝ)+1))
    linarith

/-- A functional that is small for laws near `a` has a small mean. -/
theorem Stage.near_mean (i : ℕ) {F : FiniteLaw (Labels ((Stage.chain S).N i+1) L) → ℝ}
    {x y : ℝ} (hy : 0 ≤ y)
    (h₁ : ∀ P, Near M π a (firstTests g i) (1/((i:ℝ)+1)) (emp P) → F P ≤ x*inner₂ M π (emp P))
    (h₂ : ∀ P, F P ≤ x*inner₂ M π (emp P)+y) :
    (Stage.chain S).mean M i F ≤ (x+y/((i:ℝ)+1))*(Stage.chain S).A M i := by
  let B : FiniteLaw (Labels ((Stage.chain S).N i+1) L) → ℝ :=
    hit fun P => ¬Near M π a (firstTests g i) (1/((i:ℝ)+1)) (emp P)
  have h₃ := (Stage.chain S).mean_mono M i (F := F) (G := fun P => x*inner₂ M π (emp P)+y*B P)
    fun P => by
      by_cases h : Near M π a (firstTests g i) (1/((i:ℝ)+1)) (emp P)
      · have : B P = 0 := ite_eq_right (not_not.mpr h)
        rw [this,mul_zero,add_zero]
        exact h₁ P h
      · have : B P = 1 := ite_eq_left h
        rw [this,mul_one]
        exact h₂ P
  rw [(Stage.chain S).mean_add,(Stage.chain S).mean_mul,(Stage.chain S).mean_mul] at h₃
  have h₄ : (Stage.chain S).mean M i B ≤ (Stage.chain S).A M i*(1/((i:ℝ)+1)) :=
    (S i).near.trans (Stage.costs S i).2.2.2
  have h₅ := mul_le_mul_of_nonneg_left h₄ hy
  change _ ≤ x*(Stage.chain S).A M i+_ at h₃
  apply h₃.trans
  rw [add_mul]
  refine add_le_add le_rfl (h₅.trans_eq ?_)
  ring

end errors
end Inside
end Visibility

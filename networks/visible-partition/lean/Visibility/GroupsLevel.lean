module
public import Visibility.GroupsFixed

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Marks that are fine enough for one level. One small number measures the
closeness of the messages, the length of the store and the size of the slots. -/

set_option linter.unusedSectionVars false

namespace Route
open MarkFlow Marks Twin Split Tails ReplicaMetric MeasureTheory Astra.Binary
universe u v w
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

section gain

/-- The information of one mark, as a test of its message. -/
def gainTest (N : SBM L) : C(Msg L,ℝ) :=
  ⟨fun v => N.prior.expect fun a => Λ (N.field a v),
    continuous_finsetSum _ fun a _ => continuous_const.mul (SBM.lam_cont.comp (N.field_cont a))⟩

theorem gain_test {Z : Type*} [Fintype Z] (N : SBM L) (ν : FiniteLaw Z) (w : Z → Msg L) :
    gain N ν w = ν.expect fun z => gainTest N (w z) := rfl

theorem pair_test (N : SBM L) (a : N.Domain) :
    N.pair N.top a = Visibility.Star.eval (gainTest N) a.val := by
  rw [N.pair_top]
  change _ = ∫ u, ∑ l, N.prior.weight l*Λ (N.field l u) ∂a.val.toMeasure
  have hi (l : L) : Integrable (fun u => N.prior.weight l*Λ (N.field l u)) a.val.toMeasure :=
    compact_int (continuous_const.mul (SBM.lam_cont.comp (N.field_cont l)))
  rw [integral_finsetSum _ fun l _ => hi l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  congr 1
  have hc : Continuous fun u : Msg L => N.field l u*Real.log (N.field l u) :=
    (N.field_cont l).mul ((N.field_cont l).log fun u => (N.field_pos l u).ne')
  have h₂ : Integrable (fun u => N.field l u*Real.log (N.field l u)-N.field l u) a.val.toMeasure :=
    compact_int (hc.sub (N.field_cont l))
  unfold Λ
  rw [integral_add h₂ (integrable_const _),
    integral_sub (compact_int hc) (compact_int (N.field_cont l)),N.field_mean a.property]
  simp

end gain

section flat
variable {M : SBM L} {π : Grouping L C}

theorem side_ext {X Y : Type*} [Fintype X] [Fintype Y] {W V : Side X Y} (h : W.kernel = V.kernel)
    (h' : W.base = V.base) : W = V := by
  obtain ⟨k,b,_,_⟩ := W
  obtain ⟨k',b',_,_⟩ := V
  obtain rfl : k = k' := h
  obtain rfl : b = b' := h'
  rfl

/-- On messages spread as the prior the model and its flattened form have the same fields. -/
theorem flat_field (he : M.Equitable π) {v : Msg L} (hv : v = M.liftMsg π (joined π v)) (a : L) :
    (M.flatten π).field a v = M.field a v := by
  have h₁ : M.field a v = (M.quotient π).field (π.val a) (joined π v) := by
    conv_lhs => rw [hv]
    exact M.field_lift π he a _
  rw [h₁]
  exact (joined_linear π ((M.quotient π).kernel (π.val a)) v).symm

theorem handful_flat (he : M.Equitable π) {A : Messages L} (hA : Even M π A) (K : Finset ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    handful (M.flatten π) A.w K A.pos hτ = handful M A.w K A.pos hτ := by
  refine side_ext (funext fun a => weights_ext fun o => ?_) rfl
  have h : (fun z => (M.flatten π).field a (A.w z)) = fun z => M.field a (A.w z) :=
    funext fun z => flat_field he (hA z) a
  have hs : strength (M.flatten π) A.ν A.w a = strength M A.ν A.w a := congrArg A.ν.expect h
  change chance A.ν τ K (fun z => (M.flatten π).field a (A.w z)) (strength (M.flatten π) A.ν A.w a) o =
    chance A.ν τ K (fun z => M.field a (A.w z)) (strength M A.ν A.w a) o
  rw [h,hs]

theorem bare_flat (he : M.Equitable π) {A : Messages L} (hA : Even M π A) (S : Sizes) {μ : ℝ}
    (hμ : 0 < μ) (m : ℕ) : bare (M.flatten π) S hμ A m = bare M S hμ A m := by
  unfold bare store slot
  rw [handful_flat he hA,handful_flat he hA]

end flat

section ratio
variable {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem ratio_exists (W : Side L Y) : ∃ D : ℝ, 1 ≤ D ∧ W.Ratio D := by
  have hp (a b : L) (y : Y) : 0 < (W.kernel a).weight y/(W.kernel b).weight y :=
    div_pos (W.positive _ _) (W.positive _ _)
  have h₀ : 0 ≤ ∑ a, ∑ b, ∑ y, (W.kernel a).weight y/(W.kernel b).weight y :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun y _ =>
      (hp a b y).le
  refine ⟨1+∑ a, ∑ b, ∑ y, (W.kernel a).weight y/(W.kernel b).weight y,by linarith,
    fun a b y => ?_⟩
  rw [← div_le_iff₀ (W.positive b y)]
  have h₁ := Finset.single_le_sum (f := fun y => (W.kernel a).weight y/(W.kernel b).weight y)
    (fun y _ => (hp a b y).le) (Finset.mem_univ y)
  have h₂ := Finset.single_le_sum (f := fun b => ∑ y, (W.kernel a).weight y/(W.kernel b).weight y)
    (fun b _ => Finset.sum_nonneg fun y _ => (hp a b y).le) (Finset.mem_univ b)
  have h₃ := Finset.single_le_sum
    (f := fun a => ∑ b, ∑ y, (W.kernel a).weight y/(W.kernel b).weight y)
    (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun y _ => (hp a b y).le)
      (Finset.mem_univ a)
  linarith

theorem ratio_append {W : Side L Y} {V : Side L Z} {D D' : ℝ} (hD : 0 ≤ D) (h : W.Ratio D)
    (h' : V.Ratio D') : (W.append V).Ratio (D*D') := by
  intro a b y
  change (W.kernel a).weight y.1*(V.kernel a).weight y.2 ≤
    D*D'*((W.kernel b).weight y.1*(V.kernel b).weight y.2)
  refine (mul_le_mul (h a b y.1) (h' a b y.2) (V.positive _ _).le
    (mul_nonneg hD (W.positive _ _).le)).trans_eq ?_
  ring

theorem ratio_switched {R : Side L Y} {D q : ℝ} (hD : 1 ≤ D) (h : R.Ratio D)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) : (switched R hq).Ratio D := by
  rintro a b ⟨c,y⟩
  change (coin q).weight c*(if c then R.kernel a else R.base).weight y ≤
    D*((coin q).weight c*(if c then R.kernel b else R.base).weight y)
  have hc := (coin_total_pos hq c).le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  cases c
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact le_mul_of_one_le_left (R.full y).le hD
  · simp only [↓reduceIte]
    exact h a b y

variable {π : Grouping L C}

theorem coarse_append {W : Side L Y} {V : Side L Z} (h : W.Coarse π) (h' : V.Coarse π) :
    (W.append V).Coarse π := by
  intro a b hab
  change (W.kernel a).bind (fun _ => V.kernel a) = (W.kernel b).bind (fun _ => V.kernel b)
  rw [h a b hab,h' a b hab]

theorem coarse_gate {W : Side L Y} (h : W.Coarse π) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (gate W hp).Coarse π := by
  intro a b hab
  change gatedLaw hp (W.kernel a) = gatedLaw hp (W.kernel b)
  rw [h a b hab]

theorem coarse_noise : (Side.classNoise π).Coarse π := by
  intro a b hab
  change (MarkFlow.noisy : Side C C).kernel (π.val a) = (MarkFlow.noisy : Side C C).kernel (π.val b)
  rw [hab]

theorem coarse_tensor {W : Side L Y} (h : W.Coarse π) (m : ℕ) :
    (Side.tensor fun _ : Fin m => W).Coarse π := by
  intro a b hab
  change (FiniteLaw.pi fun _ : Fin m => W.kernel a) = FiniteLaw.pi fun _ : Fin m => W.kernel b
  rw [h a b hab]

theorem coarse_bare {M : SBM L} (he : M.Equitable π) {A : Messages L} (hA : Even M π A) (S : Sizes)
    {μ : ℝ} (hμ : 0 < μ) (m : ℕ) : (bare M S hμ A m).Coarse π := by
  have h (K : Finset ℕ) {τ : ℝ} (hτ : 0 < τ) : (handful M A.w K A.pos hτ).Coarse π := by
    intro a b hab
    rw [even_handful he hA K hτ a,even_handful he hA K hτ b,hab]
  exact coarse_append (h _ S.hθ) (coarse_tensor (h _ hμ) m)

end ratio

/-- Marks whose size is measured by `δ` are good enough for the level `T`. -/
def Ready (N : SBM L) (T θ s : ℝ) (a : N.Domain) (Φ : Finset C(Msg L,ℝ)) (ε δ : ℝ) : Prop :=
  ∃ η : ℝ, δ ≤ η ∧ Close.{u,0,u} N T a s Φ ε η ∧ Close.{u,0,0} N T a s Φ ε η ∧
    ∀ A : Messages L, Under A.ν A.w a.val → N.pair N.top a-δ ≤ gain N A.ν A.w →
      ∀ S : Sizes, S.θ = θ → 1/δ ≤ S.N → ∀ (μ : ℝ) (hμ : 0 < μ), μ ≤ δ →
        ∀ x : ℝ, 0 ≤ x → ∀ m : ℕ, x+θ+m*μ ≤ T → T ≤ x+θ+(m+3)*μ →
          (bare N S hμ A m).Below N a (T-x) ∧
          (T-x)*N.pair N.top a-(bare N S hμ A m).average N.top.val ≤ η ∧
          (T-x)*N.pair N.top a-(bare N S hμ A m).average N.top.val ≤ ε

theorem ready_small [Nonempty L] {N : SBM L} (hN : LittleLoss N) {T θ s : ℝ} {a : N.Domain}
    (h : N.NearUnique.{u,0} T a) (hs : s < T) (hθ : 0 < θ) (Φ : Finset C(Msg L,ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc 0 δ₀, Ready N T θ s a Φ ε δ := by
  obtain ⟨η₁,hη₁,hc₁⟩ := close_exists.{u,0,u} h hs Φ hε
  obtain ⟨η₂,hη₂,hc₂⟩ := close_exists.{u,0,0} h hs Φ hε
  obtain ⟨η,hη,hle₁,hle₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₁ η₂,lt_min hη₁ hη₂,min_le_left _ _,min_le_right _ _⟩
  have hc : Close.{u,0,u} N T a s Φ ε η := fun x hx hxs Y Z _ _ W E hW hl hE =>
    hc₁ hx hxs W E hW (hl.trans hle₁) (hE.mono hle₁)
  have hc' : Close.{u,0,0} N T a s Φ ε η := fun x hx hxs Y Z _ _ W E hW hl hE =>
    hc₂ hx hxs W E hW (hl.trans hle₂) (hE.mono hle₂)
  obtain ⟨η',N₀,μ₀,hη',hμ₀,hL⟩ := hN T θ (min η ε) a hθ (lt_min hη hε)
  refine ⟨min η (min η' (min μ₀ (1/(N₀+1)))),by positivity,fun δ hδ => ⟨η,?_,hc,hc',?_⟩⟩
  · exact hδ.2.trans (min_le_left _ _)
  have h₁ : δ ≤ η' := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : δ ≤ μ₀ := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have h₃ : δ ≤ 1/(N₀+1) := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  intro A hA hg S hS hSN μ hμ hμδ x hx m h₄ h₅
  have h₆ : N₀ ≤ S.N := by
    have h₇ : (N₀:ℝ)+1 ≤ 1/δ := by
      rw [le_div_iff₀ hδ.1]
      rw [le_div_iff₀ (by positivity)] at h₃
      linarith
    have h₈ : (N₀:ℝ) ≤ S.N := by linarith
    exact_mod_cast h₈
  obtain ⟨k₁,k₂⟩ := hL A hA (by linarith) S hS h₆ μ hμ (hμδ.trans h₂) x hx m h₄ h₅
  exact ⟨k₁,k₂.trans (min_le_left _ _),k₂.trans (min_le_right _ _)⟩

end Route
end Visibility

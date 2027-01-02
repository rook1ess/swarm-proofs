module
public import Visibility.GroupsPoint
public import Visibility.GroupsTasks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The chance that the posteriors are not typical at one point of the path, in
terms of three tail bounds and of the relative entropy of all data. -/

set_option linter.unusedSectionVars false

namespace Twin
open Pin Real
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem append_expect (W : Side X Y) (V : Side X Z) (P : FiniteLaw X) (f : Y × Z → ℝ) :
    (P.output (W.append V).kernel).expect f = (P.output W.kernel).expect fun y =>
      ((P.posterior W.kernel y).output V.kernel).expect fun z => f (y,z) := by
  rw [expect,Fintype.sum_prod_type,expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [W.split_output,mul_assoc]

theorem condition_add (K : X → FiniteLaw Y) (F G : Eval X) (P : FiniteLaw X) :
    condition K (fun P => F P+G P) P = condition K F P+condition K G P := expect_add _ _ _

theorem condition_mono (K : X → FiniteLaw Y) {F G : Eval X} (h : ∀ P, F P ≤ G P)
    (P : FiniteLaw X) : condition K F P ≤ condition K G P := expect_mono _ fun _ => h _

/-- An event about two successive posteriors of the second model. -/
theorem late_event (W W' : Side X Y) (V : Side X Z) (E : FiniteLaw X → FiniteLaw X → Prop)
    {u : ℝ} (hu : 0 < u) (P : FiniteLaw X)
    (h : condition W'.kernel (fun Q => condition V.kernel (hit (E Q)) Q) P ≤ exp (-u)) :
    twin W.kernel W'.kernel (fun P Q => twin V.kernel V.kernel (fun _ Q' => hit (E Q) Q') P Q) P P ≤
      (cost (W.append V).kernel (W'.append V).kernel P P+1)/u := by
  let A : Y × Z → Prop := fun y =>
    E (P.posterior W'.kernel y.1) ((P.posterior W'.kernel y.1).posterior V.kernel y.2)
  have h₁ : Visibility.prob (P.output (W'.append V).kernel) A =
      condition W'.kernel (fun Q => condition V.kernel (hit (E Q)) Q) P :=
    append_expect W' V P (hit A)
  have h₂ : Visibility.prob (P.output (W.append V).kernel) A =
      twin W.kernel W'.kernel (fun P Q => twin V.kernel V.kernel
        (fun _ Q' => hit (E Q) Q') P Q) P P := append_expect W V P (hit A)
  rw [← h₂]
  exact twin_event (W.append V) (W'.append V) P P hu (h₁.trans_le h)

theorem twin_integrable (K K' : X → FiniteLaw Y) {g : ℝ → Pair X} {a b : ℝ}
    (hg : ∀ P Q, IntervalIntegrable (fun r => g r P Q) MeasureTheory.volume a b)
    (P Q : FiniteLaw X) :
    IntervalIntegrable (fun r => twin K K' (g r) P Q) MeasureTheory.volume a b := by
  have h := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := a) (b := b) Finset.univ
    (f := fun (y : Y) r => (P.output K).weight y*g r (P.posterior K y) (Q.posterior K' y))
    fun y _ => (hg _ _).const_mul _
  refine h.congr fun r _ => ?_
  simp [twin,expect]

theorem twin_integral (K K' : X → FiniteLaw Y) {g : ℝ → Pair X} {a b : ℝ}
    (hg : ∀ P Q, IntervalIntegrable (fun r => g r P Q) MeasureTheory.volume a b)
    (P Q : FiniteLaw X) : twin K K' (fun P Q => ∫ r in a..b, g r P Q) P Q =
      ∫ r in a..b, twin K K' (g r) P Q := by
  simp only [twin,expect]
  rw [intervalIntegral.integral_finsetSum fun y _ => (hg _ _).const_mul _]
  simp only [intervalIntegral.integral_const_mul]

end Twin

namespace Route
open MarkFlow Marks Twin Split Pin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

/-- One of the test functions has a larger mean over the class posteriors than
over the marks. -/
def High (π : Grouping L C) (A : Messages L) (F : Finset C(Msg C,ℝ)) (η : ℝ) {n : ℕ} [NeZero n]
    (P : FiniteLaw (Labels n L)) : Prop :=
  ∃ f ∈ F, A.ν.expect (fun z => f (joined π (A.w z)))+η <
    (uniform (Fin n)).expect fun j => f (coarse π P j)

/-- The test functions control the relative entropies of all pairs. -/
def Net (N : SBM C) (ε : ℝ) (F : Finset C(Msg C,ℝ)) (η : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (μ : FiniteLaw I) (ν : FiniteLaw J)
    (w : I → Msg C) (w' : J → Msg C),
    (∀ f ∈ F, μ.expect (fun i => f (w i)) ≤ ν.expect (fun j => f (w' j))+η) →
    ∀ u v : Msg C, μ.expect (fun i => Split.edgeKL N u v (w i)) ≤
      ν.expect (fun j => Split.edgeKL N u v (w' j))+ε*Split.gapSq u v

variable {M : SBM L} {π : Grouping L C} {S : Sizes} {μ q : ℝ} {hμ : 0 < μ} {A : Messages L}
  {m : ℕ} {hq : q ∈ Set.Ioo (0:ℝ) 1} {F : Finset C(Msg C,ℝ)} {η ε δ : ℝ}

theorem net_bound (h : Net (M.quotient π) ε F η) {n : ℕ} [NeZero n] {P : FiniteLaw (Labels n L)}
    (hP : ¬High π A F η P) (u v : Msg C) :
    ∑ j, edgeKL (M.quotient π) u v (coarse π P j) ≤ n*(rateRef M π A u v+ε*gapSq u v) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h₁ := h (uniform (Fin n)) A.ν (coarse π P) (fun z => joined π (A.w z))
    (fun f hf => not_lt.mp fun h' => hP ⟨f,hf,h'⟩) u v
  rw [expect_uniform,Fintype.card_fin,div_le_iff₀' hn] at h₁
  exact h₁

open scoped Classical in
theorem typical_cover (h : Net (M.quotient π) ε F η) {n : ℕ} [NeZero n] (V : Fin n → Msg C)
    (P Q : FiniteLaw (Labels n L)) :
    hit (fun P => ¬Typical M π (rateRef M π A) ε δ V P Q) P ≤ hit (High π A F η) P+
      hit (fun Q => High π A F η Q ∨ δ*n < away π V Q) Q := by
  have n₁ : 0 ≤ hit (High π A F η) P := (hit_mem _ _).1
  have n₂ : 0 ≤ hit (fun Q => High π A F η Q ∨ δ*n < away π V Q) Q := (hit_mem _ _).1
  by_cases h₁ : High π A F η P
  · have e : hit (High π A F η) P = 1 := ite_eq_left h₁
    have := (hit_mem (fun P => ¬Typical M π (rateRef M π A) ε δ V P Q) P).2
    linarith
  by_cases h₂ : High π A F η Q ∨ δ*n < away π V Q
  · have e : hit (fun Q => High π A F η Q ∨ δ*n < away π V Q) Q = 1 := ite_eq_left h₂
    have := (hit_mem (fun P => ¬Typical M π (rateRef M π A) ε δ V P Q) P).2
    linarith
  · have h₃ : Typical M π (rateRef M π A) ε δ V P Q :=
      ⟨net_bound h fun h => h₂ (.inl h),net_bound h h₁,not_lt.mp fun h => h₂ (.inr h)⟩
    have e : hit (fun P => ¬Typical M π (rateRef M π A) ε δ V P Q) P = 0 :=
      ite_eq_right (not_not.mpr h₃)
    linarith

/-- The chance of atypical posteriors at one point of the path. -/
theorem atypical_le (h : Net (M.quotient π) ε F η) {n : ℕ} [NeZero n] {x b : ℝ}
    (sm : Small (x/n) b) (hm : ∀ a c, M.kernel a c ≤ b)
    (hw : ∀ a c, (M.quotient π).kernel a c ≤ b) {p u : ℝ} (hu : 0 < u)
    (h₁ : ∀ r (hr : r ∈ Set.Ioo (0:ℝ) 1), r ≤ S.z →
      condition ((early M π S hμ A m hq (M.network (n := n) sm hm)).append (last π hr n)).kernel
        (hit (High π A F η)) (M.iid n) ≤ p)
    (h₂ : ∀ r (hr : r ∈ Set.Ioo (0:ℝ) 1), r ≤ S.z →
      condition ((early M π S hμ A m hq ((M.flatten π).network (n := n) sm
        fun a c => hw (π.val a) (π.val c))).append (last π hr n)).kernel
          (hit (High π A F η)) (M.iid n) ≤ Real.exp (-u)/2)
    (h₃ : ∀ r (hr : r ∈ Set.Ioo (0:ℝ) 1), r ≤ S.z →
      condition (early M π S hμ A m hq ((M.flatten π).network (n := n) sm
        fun a c => hw (π.val a) (π.val c))).kernel (fun Q => condition (last π hr n).kernel
          (hit fun Q' => δ*n < away π (coarse π Q) Q') Q) (M.iid n) ≤ Real.exp (-u)/2) :
    staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q x
        (atypical M π (rateRef M π A) ε δ S.z) (M.iid n) (M.iid n) ≤
      S.z/2*p+(total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q x
        (M.iid n) (M.iid n)+S.z/2)/u := by
  let D := M.iid n
  let G := M.network (n := n) sm hm
  let G' := (M.flatten π).network (n := n) sm fun a c => hw (π.val a) (π.val c)
  let K := early M π S hμ A m hq G
  let K' := early M π S hμ A m hq G'
  let B := ((before M π S hμ A m hq).column n).kernel
  let T := fun r : ℝ => twin B B (thin π r (cost G.kernel G'.kernel)) D D
  have hz := S.hz
  have iT (P Q : FiniteLaw (Labels n L)) : IntervalIntegrable
      (fun r => thin π r (cost G.kernel G'.kernel) P Q) MeasureTheory.volume (S.z/2) S.z :=
    thin_integrable π _ P Q _ _
  have eT : total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q x D D =
      ∫ r in (S.z/2)..S.z, T r := by
    refine (before_twin M π S hμ A m hq _ D D).symm.trans ?_
    exact twin_integral B B iT D D
  let H : ℝ → Pair (Labels n L) := fun r P Q => thin π r (fun P' Q' =>
    hit (fun P' => ¬Typical M π (rateRef M π A) ε δ (coarse π Q) P' Q') P') P Q
  have iH (P Q : FiniteLaw (Labels n L)) : IntervalIntegrable (fun r => H r P Q)
      MeasureTheory.volume (S.z/2) S.z := thin_integrable π _ P Q _ _
  have eH : staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q x
      (atypical M π (rateRef M π A) ε δ S.z) D D =
      ∫ r in (S.z/2)..S.z, twin K.kernel K'.kernel (H r) D D := by
    refine (early_twin M π S hμ A m hq G G' _ D D).symm.trans ?_
    exact twin_integral K.kernel K'.kernel iH D D
  have point (r : ℝ) (hr : r ∈ Set.Icc (S.z/2) S.z) :
      twin K.kernel K'.kernel (H r) D D ≤ p+(T r+1)/u := by
    have hr₀ : r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1,hz.1],hr.2.trans_lt hz.2⟩
    let V := last π hr₀ n
    let E : FiniteLaw (Labels n L) → FiniteLaw (Labels n L) → Prop := fun Q Q' =>
      High π A F η Q' ∨ δ*n < away π (coarse π Q) Q'
    have hV (F : Pair (Labels n L)) : thin π r F = twin V.kernel V.kernel F :=
      (last_twin π hr₀ F).symm
    have b₁ : twin K.kernel K'.kernel (H r) D D ≤
        twin K.kernel K'.kernel (fun P Q => twin V.kernel V.kernel
          (fun P' _ => hit (High π A F η) P') P Q+twin V.kernel V.kernel
            (fun _ Q' => hit (E Q) Q') P Q) D D := by
      refine twin_mono _ _ D D fun P Q => ?_
      change thin π r _ P Q ≤ _
      rw [hV,← twin_add]
      exact twin_mono _ _ P Q fun P' Q' => typical_cover h _ P' Q'
    rw [twin_add] at b₁
    have b₂ : twin K.kernel K'.kernel (twin V.kernel V.kernel
        (fun P' _ => hit (High π A F η) P')) D D ≤ p := by
      have := twin_append K K' V V D D fun P' _ => hit (High π A F η) P'
      rw [← this]
      exact h₁ r hr₀ hr.2
    have b₃ : condition K'.kernel (fun Q => condition V.kernel (hit (E Q)) Q) D ≤ Real.exp (-u) := by
      have c₁ : condition K'.kernel (fun Q => condition V.kernel (hit (E Q)) Q) D ≤
          condition K'.kernel (fun Q => condition V.kernel (hit (High π A F η)) Q+
            condition V.kernel (hit fun Q' => δ*n < away π (coarse π Q) Q') Q) D := by
        refine condition_mono _ (fun Q => ?_) D
        rw [← condition_add]
        refine condition_mono _ (fun Q' => ?_) Q
        unfold hit
        by_cases a₁ : High π A F η Q'
        · simp only [E,a₁,true_or,↓reduceIte]
          split <;> norm_num
        · by_cases a₂ : δ*n < away π (coarse π Q) Q' <;> simp [E,a₁,a₂]
      have c₂ := h₂ r hr₀ hr.2
      have c₃ := h₃ r hr₀ hr.2
      have c₄ : condition K'.kernel (condition V.kernel (hit (High π A F η))) D =
          condition (K'.append V).kernel (hit (High π A F η)) D :=
        (Side.append_condition K' V D _).symm
      rw [condition_add,c₄] at c₁
      linarith
    have b₄ := late_event K K' V E hu D b₃
    have e₁ : cost (K.append V).kernel (K'.append V).kernel D D = T r :=
      (early_cost M π S hμ A m hq hr₀ G G' D).trans
        (before_twin M π S hμ A m hq _ D D).symm
    rw [e₁] at b₄
    exact b₁.trans (add_le_add b₂ b₄)
  rw [eH,eT]
  have hT : IntervalIntegrable T MeasureTheory.volume (S.z/2) S.z := twin_integrable B B iT D D
  have hc (c : ℝ) : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume (S.z/2) S.z :=
    continuous_const.intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on (by linarith [hz.1])
    (twin_integrable K.kernel K'.kernel iH D D)
    ((hc p).add ((hT.add (hc 1)).div_const u)) point).trans_eq ?_
  rw [intervalIntegral.integral_add (hc p) ((hT.add (hc 1)).div_const u),
    intervalIntegral.integral_div,intervalIntegral.integral_add hT (hc 1),
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

end Route
end Visibility

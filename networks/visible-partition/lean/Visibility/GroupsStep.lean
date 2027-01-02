module
public import Visibility.GroupsTypical

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Typicality and the hidden part at all points of one step of the path. -/

set_option linter.unusedSectionVars false

namespace Route
open MarkFlow Marks Twin Split Tails ReplicaMetric Pin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {S : Sizes} {μ : ℝ} {hμ : 0 < μ}

theorem condition_scale {X Y : Type*} [Fintype X] [Fintype Y] (K : X → FiniteLaw Y) (c : ℝ)
    (F : Eval X) (P : FiniteLaw X) : condition K (fun P => c*F P) P = c*condition K F P :=
  expect_mul_left _ _ _

/-- The conclusion of the stability theorem for one tolerance. -/
def Steadfast (N : SBM L) (π : Grouping L C) (T ε κ ρ : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ v ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type} [Fintype Y] (W : Side L Y), W.Ratio D →
        ∀ (hv : v ∈ Set.Ioo (0:ℝ) 1) (hz : v*ρ ∈ Set.Ioo (0:ℝ) 1),
          W.extra (gate (Side.classNoise π) hv) N t n/v-
            W.extra (gate (Side.classNoise π) hz) N t n/(v*ρ) ≤ κ*n →
          ∀ u (hu : u ∈ Set.Ioo (0:ℝ) 1), u ≤ v*ρ →
            (W.append (gate (Side.classNoise π) hz)).fullEval N (n := n) t (fun P =>
              Pin.condition ((gate (Side.classNoise π) hu).column n).kernel
                (hit fun Q => ε*n < Split.away π (Split.coarse π P) Q) P) ≤ Real.exp (-(c*n))

/-- The class posteriors are hardly moved by the last layer. -/
theorem shift_tail {N : SBM L} {T ε κ ρ v J₀ J₁ x y b : ℝ} (hst : Steadfast N π T (ε/4) κ ρ)
    (hε : 0 < ε) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hS : S.z = v*ρ) {A : Messages L} {m : ℕ}
    (hup : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → t ≤ y → (partway M S hμ A m hq).extra (gate (Side.classNoise π) hv) N t n ≤
        J₁*v*n)
    (hlow : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, x ≤ t → Small (t/n) b → J₀*S.z*n ≤
        (partway M S hμ A m hq).extra (gate (Side.classNoise π) S.hz) N t n)
    (hJ : J₁-J₀ ≤ κ) (hy : y ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → x ≤ t → t ≤ y → Small (t/n) b →
        ∀ (G : Side (Labels n L) (Graph n)), G.kernel = N.channel t →
          ∀ r (hr : r ∈ Set.Ioo (0:ℝ) 1), r ≤ S.z →
            condition (early M π S hμ A m hq G).kernel (fun Q => condition (last π hr n).kernel
              (hit fun Q' => ε*n < away π (coarse π Q) Q') Q) (N.iid n) ≤ Real.exp (-(c*n)) := by
  obtain ⟨θ,K,z,hθ,hz⟩ := S
  dsimp only at hS hlow ⊢
  subst hS
  obtain ⟨D₁,hD₁,h₁⟩ := ratio_exists (slot M hμ A)
  obtain ⟨D₂,hD₂,h₂⟩ := ratio_exists (bare M ⟨θ,K,v*ρ,hθ,hz⟩ hμ A m)
  obtain ⟨c,hc,h⟩ := hst (D₁*D₂) (one_le_mul_of_one_le_of_one_le hD₁ hD₂) v hv
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,hup,hlow,exp_absorb (4/ε) hc] with n hn hu hl he _ q hq t ht hxt hty sm G hG r hr hrz
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hW : (partway M ⟨θ,K,v*ρ,hθ,hz⟩ hμ A m hq).Ratio (D₁*D₂) :=
    ratio_append (zero_le_one.trans hD₁) (ratio_switched hD₁ h₁ hq) h₂
  have g₁ := hu q hq t ht hty
  have g₂ := hl q hq t hxt sm
  have h₃ := hn t ⟨ht,hty.trans hy⟩ _ hW hv hz (by
    have k₁ : (partway M ⟨θ,K,v*ρ,hθ,hz⟩ hμ A m hq).extra (gate (Side.classNoise π) hv) N t n/v ≤
        J₁*n := by
      rw [div_le_iff₀ hv.1]
      linarith
    have k₂ : J₀*n ≤ (partway M ⟨θ,K,v*ρ,hθ,hz⟩ hμ A m hq).extra
        (gate (Side.classNoise π) hz) N t n/(v*ρ) := by
      rw [le_div_iff₀ hz.1]
      linarith
    have k₃ := mul_le_mul_of_nonneg_right hJ hn₀.le
    linarith) r hr hrz
  have h₄ := (condition_mono (early M π ⟨θ,K,v*ρ,hθ,hz⟩ hμ A m hq G).kernel
    (fun Q => late_tail hε hr (coarse π Q) Q) (N.iid n)).trans_eq
      (condition_scale _ (4/ε) (fun Q => condition ((gate (Side.classNoise π) hr).column n).kernel
        (hit fun Q' => ε/4*n < away π (coarse π Q) Q') Q) _)
  refine h₄.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans he)
  exact (le_of_eq (early_full N G hG _ (N.iid n))).trans h₃

section point
variable [DecidableEq L] {A : Messages L} {F : Finset C(Msg C,ℝ)} {ε δ η x y b : ℝ} {m k : ℕ}

/-- The chance of atypical posteriors is small compared with the relative entropy
per vertex, uniformly over one step of the path. -/
theorem typical_point (hnet : Net (M.quotient π) ε F η) (hη : 0 < η)
    (hF : ∀ f ∈ F, Supported f) (hk : m+1 ≤ k) (hb : 1 ≤ b) (hy : 0 < y)
    (hm : ∀ a c, M.kernel a c ≤ b) (hw : ∀ a c, (M.quotient π).kernel a c ≤ b)
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∑ f ∈ F, 2*‖f‖/(η/2)*(upper M π S hμ A k).fullEval M (n := n) y (hit fun P =>
        A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
          Visibility.Star.eval (pull π f) (SBM.emp P)) ≤ Real.exp (-(c*n)))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∑ f ∈ F, 2*‖f‖/(η/2)*(upper M π S hμ A k).fullEval (M.flatten π) (n := n) y (hit fun P =>
        A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
          Visibility.Star.eval (pull π f) (SBM.emp P)) ≤ Real.exp (-(c*n)))
    (h₃ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → x ≤ t → t ≤ y → Small (t/n) b →
        ∀ (G : Side (Labels n L) (Graph n)), G.kernel = (M.flatten π).channel t →
          ∀ r (hr : r ∈ Set.Ioo (0:ℝ) 1), r ≤ S.z →
            condition (early M π S hμ A m hq G).kernel (fun Q => condition (last π hr n).kernel
              (hit fun Q' => δ*n < away π (coarse π Q) Q') Q) ((M.flatten π).iid n) ≤
                Real.exp (-(c*n))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (_ : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → x ≤ t → t ≤ y →
        n*staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t
          (atypical M π (rateRef M π A) ε δ S.z) (M.iid n) (M.iid n) ≤
            B*(1+total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q t
              (M.iid n) (M.iid n)) := by
  obtain ⟨c₁,hc₁,h₁⟩ := h₁
  obtain ⟨c₂,hc₂,h₂⟩ := h₂
  obtain ⟨c₃,hc₃,h₃⟩ := h₃
  let c := min c₂ c₃/2
  have hc : 0 < c := by have := lt_min hc₂ hc₃; positivity
  have hz := S.hz
  refine ⟨1/c₁+1/c,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,exp_absorb 2 hc₂,exp_absorb 2 hc₃,
    SBM.small_eventually hy hb] with n e₁ e₂ e₃ e₄ e₅ sm _ q hq t ht hxt hty
  have hn : (0:ℝ) < n := sm.1
  have smt : Small (t/n) b := sm.2.reduce (div_pos ht hn) (div_le_div_of_nonneg_right hty hn.le)
  have small {a : ℝ} (ha : c ≤ a/2) (h : 2*Real.exp (-(a*n)) ≤ Real.exp (-(a/2*n))) :
      Real.exp (-(a*n)) ≤ Real.exp (-(c*n))/2 := by
    have : Real.exp (-(a/2*n)) ≤ Real.exp (-(c*n)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right ha hn.le))
    linarith
  have l₂ : c ≤ c₂/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have l₃ : c ≤ c₃/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hh := atypical_le (S := S) (hμ := hμ) (A := A) (m := m) (hq := hq) (δ := δ) hnet smt hm hw
    (p := Real.exp (-(c₁*n))) (u := c*n) (by positivity)
    (fun r hr hrz => by
      refine (high_tail M (coarser_refl A) hk hr hrz ht.le hty smt sm.2 hm hF hη _).trans ?_
      refine le_trans (le_of_eq ?_) e₁
      refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
      exact Side.append_condition _ _ _ _)
    (fun r hr hrz => by
      refine ((high_tail (M.flatten π) (coarser_refl A) hk hr hrz ht.le hty smt sm.2
        (fun a c => hw (π.val a) (π.val c)) hF hη _).trans ?_).trans (small l₂ e₄)
      refine le_trans (le_of_eq ?_) e₂
      refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
      exact Side.append_condition _ _ _ _)
    (fun r hr hrz => (e₃ q hq t ht hxt hty smt _ rfl r hr hrz).trans (small l₃ e₅))
  let X := total M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) S.z q t (M.iid n) (M.iid n)
  have hX : 0 ≤ X := by
    have hg := M.network smt hm
    refine averaged_nonneg _ _ (fun P Q => twin_nonneg _ _ P Q fun P Q =>
      window_nonneg π hz.1.le (fun P Q => ?_) P Q) _ _
    exact cost_nonneg (M.network smt hm) ((M.flatten π).network smt
      fun a c => hw (π.val a) (π.val c)) P Q
  have h₅ : n*Real.exp (-(c₁*n)) ≤ 1/c₁ := by
    rw [le_div_iff₀ hc₁,Real.exp_neg]
    have h₆ := Real.add_one_le_exp (c₁*n)
    have h₇ := Real.exp_pos (c₁*n)
    rw [mul_right_comm,← div_eq_mul_inv,div_le_one h₇]
    linarith
  have h₆ := mul_le_mul_of_nonneg_left hh hn.le
  refine h₆.trans ?_
  have h₇ : n*(S.z/2*Real.exp (-(c₁*n))+(X+S.z/2)/(c*n)) =
      S.z/2*(n*Real.exp (-(c₁*n)))+(X+S.z/2)/c := by
    field_simp
  change n*(S.z/2*Real.exp (-(c₁*n))+(X+S.z/2)/(c*n)) ≤ (1/c₁+1/c)*(1+X)
  rw [h₇]
  have h₈ : S.z/2*(n*Real.exp (-(c₁*n))) ≤ 1*(1/c₁) :=
    mul_le_mul (by linarith [hz.2]) h₅ (by positivity) zero_le_one
  have h₉ : (X+S.z/2)/c ≤ 1/c*(1+X) := by
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [hz.2]) hc.le
  have h₁₀ : 0 ≤ 1/c₁*X := by positivity
  linarith

theorem hidden_bent (M : SBM L) (π : Grouping L C) (n : ℕ) :
    Bent fun P : FiniteLaw (Labels n L) => hiddenPart M π P :=
  (Bent.sum _ fun _ _ => Bent.square _).mul (by positivity)

/-- The hidden part at the points of one step is at most the one of a richer network. -/
theorem hidden_point {A' : Messages L} (hA : Coarser A A') (hk : m+1 ≤ k) (hb : 1 ≤ b) (hy : 0 < y)
    (hm : ∀ a c, M.kernel a c ≤ b) (hw : ∀ a c, (M.quotient π).kernel a c ≤ b) {B : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], M.hiddenPower π (upper M π S hμ A' k) y n ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (_ : q ∈ Set.Ioo (0:ℝ) 1), ∀ t, 0 < t → t ≤ y →
      staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t
        (window π S.z fun P _ => hiddenPart M π P) (M.iid n) (M.iid n) ≤ S.z/2*B := by
  have hz := S.hz
  filter_upwards [h,SBM.small_eventually hy hb] with n h sm _ q hq t ht hty
  have hn : (0:ℝ) < n := sm.1
  have smt : Small (t/n) b := sm.2.reduce (div_pos ht hn) (div_le_div_of_nonneg_right hty hn.le)
  let D := M.iid n
  let G := M.network (n := n) smt hm
  let G' := (M.flatten π).network (n := n) smt fun a c => hw (π.val a) (π.val c)
  let K := early M π S hμ A m hq G
  let K' := early M π S hμ A m hq G'
  let H : Pair (Labels n L) := fun P _ => hiddenPart M π P
  have iH (P Q : FiniteLaw (Labels n L)) : IntervalIntegrable (fun r => thin π r H P Q)
      MeasureTheory.volume (S.z/2) S.z := thin_integrable π _ P Q _ _
  have e : staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t
      (window π S.z H) D D = ∫ r in (S.z/2)..S.z, twin K.kernel K'.kernel (thin π r H) D D := by
    refine (early_twin M π S hμ A m hq G G' _ D D).symm.trans ?_
    exact twin_integral K.kernel K'.kernel iH D D
  have point (r : ℝ) (hr : r ∈ Set.Icc (S.z/2) S.z) :
      twin K.kernel K'.kernel (thin π r H) D D ≤ B := by
    have hr₀ : r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1,hz.1],hr.2.trans_lt hz.2⟩
    let V := last π hr₀ n
    have e₁ : thin π r H = twin V.kernel V.kernel H := (last_twin π hr₀ H).symm
    rw [e₁,← twin_append K K' V V D D H]
    have hs := early_single (M := M) (π := π) (S := S) (hμ := hμ) (A := A) (m := m) (hq := hq)
      M hA hk hr₀ hr.2 ht.le hty smt sm.2 hm
    refine (hs.condition_le (hidden_bent M π n) D).trans (le_trans (le_of_eq ?_) h)
    exact Side.append_condition _ _ _ _
  change staged M π (slot M hμ A) 1 ((bundle M π S hμ A m).column n) q t (window π S.z H) D D ≤ _
  rw [e]
  refine (intervalIntegral.integral_mono_on (by linarith [hz.1])
    (twin_integrable K.kernel K'.kernel iH D D) (continuous_const.intervalIntegrable _ _)
      point).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end point

end Route
end Visibility

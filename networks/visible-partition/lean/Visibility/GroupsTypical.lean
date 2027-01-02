module
public import Visibility.GroupsLevel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The posteriors are typical at all points of one step of the path, except with
a chance that is small compared with the relative entropy per vertex. -/

set_option linter.unusedSectionVars false

/-- A constant factor is absorbed by half of the rate. -/
theorem exp_absorb (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (-(c*n)) ≤ Real.exp (-(c/2*n)) := by
  have h₁ : Tendsto (fun n : ℕ => C*Real.exp (-(c/2*n))) atTop (𝓝 (C*0)) := by
    refine Tendsto.const_mul C (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually_le_const one_pos] with n hn
  have e : Real.exp (-(c*n)) = Real.exp (-(c/2*n))*Real.exp (-(c/2*n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hn

/-- A finite sum of exponentially small terms is exponentially small. -/
theorem exp_sum {I : Type*} (F : Finset I) (C : I → ℝ) (hC : ∀ i ∈ F, 0 ≤ C i)
    (p : I → (n : ℕ) → [NeZero n] → ℝ)
    (h : ∀ i ∈ F, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      p i n ≤ Real.exp (-(c*n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∑ i ∈ F, C i*p i n ≤ Real.exp (-(c*n)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun n _ => by
      rw [Finset.sum_empty]; exact (Real.exp_pos _).le⟩
  | insert i F hi ih =>
    obtain ⟨c₁,hc₁,h₁⟩ := ih (fun j hj => hC j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨c₂,hc₂,h₂⟩ := h i (Finset.mem_insert_self _ _)
    have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    refine ⟨min c₁ c₂/2,by positivity,?_⟩
    filter_upwards [h₁,h₂,exp_absorb (C i+1) hc] with n e₁ e₂ e₃ _
    rw [Finset.sum_insert hi]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have k₁ : Real.exp (-(c₁*n)) ≤ Real.exp (-(min c₁ c₂*n)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn))
    have k₂ : Real.exp (-(c₂*n)) ≤ Real.exp (-(min c₁ c₂*n)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn))
    have k₃ := mul_le_mul_of_nonneg_left (e₂.trans k₂) (hC i (Finset.mem_insert_self _ _))
    have k₄ := e₁.trans k₁
    linarith

namespace Route
open MarkFlow Marks Twin Split Tails ReplicaMetric Pin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C} {S : Sizes} {μ : ℝ} {hμ : 0 < μ}

/-- Fewer marks with coarser messages show less. -/
theorem bare_fewer {A B : Messages L} {m k : ℕ} (h : Coarser A B) (hm : m ≤ k) :
    Single (bare M S hμ B k).kernel (bare M S hμ A m).kernel :=
  append_single (handful_coarser h S.hθ _)
    (single_trans (slots_drop _ hm) (slots_single (handful_coarser h hμ _) m))

/-- All marks of one vertex at one point of the path. -/
def partway (M : SBM L) (S : Sizes) {μ q : ℝ} (hμ : 0 < μ) (A : Messages L) (m : ℕ)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) := (switched (slot M hμ A) hq).append (bare M S hμ A m)

theorem partway_lower {A B : Messages L} {m k : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : Coarser A B) (hm : m ≤ k) :
    Single (partway M S hμ B k hq).kernel (bare M S hμ A m).kernel :=
  single_trans (Through.snd (K := (switched (slot M hμ B) hq).kernel)
    (K' := (switched (slot M hμ B) hq).kernel) (R := (bare M S hμ B k).kernel)
      (R' := (bare M S hμ B k).kernel)).left (bare_fewer h hm)

theorem partway_upper {A : Messages L} {m k : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hm : m+1 ≤ k) : Single (bare M S hμ A k).kernel (partway M S hμ A m hq).kernel := by
  have h₁ : Single (bare M S hμ A k).kernel (bare M S hμ A (m+1)).kernel :=
    bare_fewer (coarser_refl A) hm
  have h₂ : Single (bare M S hμ A (m+1)).kernel
      ((store M S A).append ((slot M hμ A).append (Side.tensor fun _ : Fin m => slot M hμ A))).kernel :=
    append_single (single_refl _)
      (iso_single (Side.split_tensor fun _ : Fin (m+1) => slot M hμ A).symm)
  have h₃ : ((store M S A).append ((slot M hμ A).append
      (Side.tensor fun _ : Fin m => slot M hμ A))).Iso
        ((slot M hμ A).append (bare M S hμ A m)) :=
    (Side.Iso.assoc _ _ _).symm.trans (((Side.Iso.comm _ _).prod (Side.Iso.refl _)).trans
      (Side.Iso.assoc _ _ _))
  exact single_trans h₁ (single_trans h₂ (single_trans (iso_single h₃)
    (append_single (switched_full _ hq) (single_refl _))))

section tail
variable [DecidableEq L] {N : SBM L} {T θ s ε δ η : ℝ} {a : N.Domain} {Φ : Finset C(Msg L,ℝ)}
  {A : Messages L} {F : Finset C(Msg C,ℝ)}

/-- The tests of the richer network are rarely high. -/
theorem upper_tail (h : Ready N T θ s a Φ ε δ) {k : ℕ}
    (hb : bare N S hμ A k = bare M S hμ A k) (hA : Under A.ν A.w a.val)
    (hg : N.pair N.top a-δ ≤ gain N A.ν A.w) (hS : S.θ = θ) (hN : 1/δ ≤ S.N) (hδ : μ ≤ δ)
    {y : ℝ} (hy : 0 < y) (hys : y ≤ s) (h₁ : y+θ+k*μ ≤ T) (h₂ : T ≤ y+θ+(k+3)*μ)
    (hE : Thin ((gate (Side.classNoise π) S.hz).append (gate (Side.classNoise π) S.hz)) δ)
    (hη : 0 < η) (hF : ∀ f ∈ F, Supported f ∧ pull π f ∈ Φ ∧
      Visibility.Star.eval (pull π f) a.val+ε ≤ A.ν.expect (fun z => f (joined π (A.w z)))+η/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∑ f ∈ F, 2*‖f‖/(η/2)*(upper M π S hμ A k).fullEval N (n := n) y (hit fun P =>
        A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
          Visibility.Star.eval (pull π f) (SBM.emp P)) ≤ Real.exp (-(c*n)) := by
  obtain ⟨η',hδη,hc,_,h⟩ := h
  obtain ⟨k₁,k₂,_⟩ := h A hA hg S hS hN μ hμ hδ y hy.le k h₁ h₂
  rw [hb] at k₁ k₂
  refine exp_sum F _ (fun f _ => by positivity) (fun f n _ =>
    (upper M π S hμ A k).fullEval N (n := n) y (hit fun P =>
      A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
        Visibility.Star.eval (pull π f) (SBM.emp P))) fun f hf => ?_
  obtain ⟨hs,hΦ,hl⟩ := hF f hf
  obtain ⟨c,hc₀,ht⟩ := Close.tail hc hy hys k₁ k₂ (hE.mono hδη) hΦ (pull_supported π hs)
  refine ⟨c,hc₀,ht.mono fun n hn _ => le_trans ?_ hn⟩
  refine condition_mono _ (fun P => condition_mono _ (fun Q => ?_) P) _
  by_cases hQ : A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
      Visibility.Star.eval (pull π f) (SBM.emp Q)
  · exact (hit_mem _ _).2.trans_eq (ite_eq_left (hl.trans hQ)).symm
  · exact (le_of_eq (ite_eq_right hQ)).trans (hit_mem _ _).1

/-- The information of the thick layer is at most the one of the upper level. -/
theorem upper_gain (h : Ready N T θ s a Φ ε δ) {k m : ℕ} (hm : m+1 ≤ k)
    (hb : bare N S hμ A k = bare M S hμ A k) (hA : Under A.ν A.w a.val)
    (hg : N.pair N.top a-δ ≤ gain N A.ν A.w) (hS : S.θ = θ) (hN : 1/δ ≤ S.N) (hδ : μ ≤ δ)
    {y : ℝ} (hy : 0 < y) (hys : y ≤ s) (h₁ : y+θ+k*μ ≤ T) (h₂ : T ≤ y+θ+(k+3)*μ)
    {v b : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hE : Thin (gate (Side.classNoise π) hv) δ)
    (hΦ : costTest (Side.classNoise π) ∈ Φ) (hkb : ∀ a c, N.kernel a c ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Small (y/n) b → ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, 0 < t → t ≤ y → (partway M S hμ A m hq).extra (gate (Side.classNoise π) hv) N t n ≤
        ((Side.classNoise π).average a.val+ε)*v*n := by
  obtain ⟨η',hδη,hc,_,h⟩ := h
  obtain ⟨k₁,k₂,_⟩ := h A hA hg S hS hN μ hμ hδ y hy.le k h₁ h₂
  rw [hb] at k₁ k₂
  filter_upwards [Close.gain_upper hc hy hys k₁ k₂ (H := Side.classNoise π) hv
    (Side.Iso.refl _) (hE.mono hδη) hΦ,
    (eventually_gt_atTop 0 : ∀ᶠ n : ℕ in atTop, 0 < n)] with n hn hn₀ _ sm q hq t ht hty
  refine (extra_mono N (gate (Side.classNoise π) hv) (partway_upper hq hm) ht.le hty
    (sm.reduce (div_pos ht (Nat.cast_pos.mpr hn₀)) ?_) sm hkb).trans hn
  exact div_le_div_of_nonneg_right hty (Nat.cast_nonneg n)

/-- The information of the thin layer is at least the one of the lower level. -/
theorem lower_gain (h : Ready N T θ s a Φ ε δ) (hL : N.MarksLoss.{u,0}) (hT : 0 < T)
    (hfix : N.Fixed T a.val) {B : Messages L} (hAB : Coarser A B) {k m : ℕ} (hm : k ≤ m)
    (hb : bare N S hμ A k = bare M S hμ A k) (hA : Under A.ν A.w a.val)
    (hg : N.pair N.top a-δ ≤ gain N A.ν A.w) (hS : S.θ = θ) (hN : 1/δ ≤ S.N) (hδ : μ ≤ δ)
    (hδ₀ : 0 < δ)
    {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (h₁ : x+θ+k*μ ≤ T) (h₂ : T ≤ x+θ+(k+3)*μ)
    {z b : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hΦ : costTest (Side.classNoise π) ∈ Φ) (hkb : ∀ a c, N.kernel a c ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1),
      ∀ t, x ≤ t → Small (t/n) b → ((Side.classNoise π).average a.val-ε)*z*n ≤
        (partway M S hμ B m hq).extra (gate (Side.classNoise π) hz) N t n := by
  obtain ⟨η',hδη,_,hc,h⟩ := h
  obtain ⟨k₁,k₂,k₃⟩ := h A hA hg S hS hN μ hμ hδ x hx k h₁ h₂
  rw [hb] at k₁ k₂ k₃
  rcases hx.eq_or_lt with rfl | hx
  · rw [sub_zero] at k₁ k₃
    have h₃ := hL hT a hfix (bare M S hμ A k) (numbered (Side.classNoise π)) k₁
    have e₁ : (numbered (Side.classNoise π)).average a.val = (Side.classNoise π).average a.val :=
      (average_iso (numbered_iso (Side.classNoise π)) a.val).symm
    have e₂ : condition (bare M S hμ A k).kernel (numbered (Side.classNoise π)).info N.prior =
        condition (bare M S hμ A k).kernel (Side.classNoise π).info N.prior := by
      refine expect_congr _ fun y => ?_
      exact (numbered_iso (Side.classNoise π)).info_eq _ |>.symm
    rw [e₁,e₂] at h₃
    refine Eventually.of_forall fun n _ q hq t ht sm => ?_
    refine le_trans ?_ (extra_marks N (gate (Side.classNoise π) hz) (partway_lower hq hAB hm) sm hkb)
    have e₃ : condition (bare M S hμ A k).kernel (gate (Side.classNoise π) hz).info N.prior =
        z*condition (bare M S hμ A k).kernel (Side.classNoise π).info N.prior := by
      unfold condition
      simp only [gate_info,expect_mul_left]
    rw [e₃]
    have h₄ : (Side.classNoise π).average a.val-ε ≤
        condition (bare M S hμ A k).kernel (Side.classNoise π).info N.prior := by linarith
    have h₅ := mul_le_mul_of_nonneg_right h₄
      (mul_nonneg hz.1.le (Nat.cast_nonneg (α := ℝ) n))
    linarith
  · have hE : Thin (Side.empty L) η' := empty_thin.mono (hδ₀.le.trans hδη)
    filter_upwards [Close.gain_lower hc hx hxs k₁ k₂ hE (H := Side.classNoise π) hz hΦ,
      (eventually_gt_atTop 0 : ∀ᶠ n : ℕ in atTop, 0 < n)] with n hn hn₀ _ q hq t ht sm
    refine hn.1.trans (extra_mono N (gate (Side.classNoise π) hz)
      (single_trans (partway_lower hq hAB hm) (iso_single (Side.Iso.unit _).symm)) hx.le ht
        (sm.reduce (div_pos hx (Nat.cast_pos.mpr hn₀)) ?_) sm hkb)
    exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg n)

end tail

end Route
end Visibility

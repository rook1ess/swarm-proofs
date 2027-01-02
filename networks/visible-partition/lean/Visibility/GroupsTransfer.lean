module
public import Visibility.GroupsEvent
public import Visibility.TailsLayer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Tail bounds and the information of a layer at one point of the path, in terms
of fixed networks. -/

set_option linter.unusedSectionVars false

namespace Route
open MarkFlow Marks Twin Split Pin Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

section tests
variable (π : Grouping L C)

theorem joined_cont : Continuous (joined π) := by
  refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
  refine continuous_finsetSum _ fun l _ => ?_
  split
  · exact coord_cont l
  · exact continuous_const

theorem joined_linear (c : C → ℝ) (v : Msg L) :
    linearTest c (joined π v) = linearTest (fun l => c (π.val l)) v := by
  change ∑ e, c e*(∑ l, if π.val l = e then v.val l else 0) = ∑ l, c (π.val l)*v.val l
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by simp

/-- A test of the posterior of the class, as a test of the posterior of the label. -/
def pull (f : C(Msg C,ℝ)) : C(Msg L,ℝ) := ⟨fun v => f (joined π v),f.continuous.comp (joined_cont π)⟩

theorem pull_supported {f : C(Msg C,ℝ)} (h : Supported f) : Supported (pull π f) := by
  refine ⟨(pull π f).continuous,fun u => ?_⟩
  obtain ⟨c,hc,hc'⟩ := h.2 (joined π u)
  exact ⟨fun l => c (π.val l),(joined_linear π c u).symm.trans hc,fun v =>
    (joined_linear π c v).symm.trans_le (hc' _)⟩

variable [DecidableEq L]

theorem joined_vertex {n : ℕ} (P : FiniteLaw (Labels n L)) (i : Fin n) :
    joined π (message P (SBM.labelsAt n i)) = coarse π P i := by
  apply Subtype.ext
  funext c
  have h := msg_sum P (SBM.labelsAt n i) fun l => if π.val l = c then 1 else 0
  refine Eq.trans ?_ h
  change ∑ l, (if π.val l = c then (message P (SBM.labelsAt n i)).val l else 0) =
    ∑ l, (if π.val l = c then 1 else 0)*(message P (SBM.labelsAt n i)).val l
  exact Finset.sum_congr rfl fun l _ => by split <;> simp

theorem pull_emp (f : C(Msg C,ℝ)) {n : ℕ} [NeZero n] (P : FiniteLaw (Labels n L)) :
    Visibility.Star.eval (pull π f) (SBM.emp P) =
      (uniform (Fin n)).expect fun i => f (coarse π P i) := by
  refine (empirical_eval _ _ _ (pull π f).continuous).trans ?_
  exact expect_congr _ fun i => congrArg f (joined_vertex π P i)

end tests

variable {M : SBM L} {π : Grouping L C} {S : Sizes} {μ q r : ℝ} {hμ : 0 < μ} {A : Messages L}
  {m : ℕ} {hq : q ∈ Set.Ioo (0:ℝ) 1} {F : Finset C(Msg C,ℝ)} {η δ : ℝ}

section tails
variable {n : ℕ} {x y b : ℝ} (N : SBM L)

/-- The data at one point of the path are the data of a richer network seen through noise. -/
theorem early_single {B : Messages L} {k : ℕ} (h : Coarser A B) (hk : m+1 ≤ k)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hz : r ≤ S.z) (hx : 0 ≤ x) (hxy : x ≤ y)
    (smx : Small (x/n) b) (smy : Small (y/n) b) (hN : ∀ a c, N.kernel a c ≤ b) :
    Single (((upper M π S hμ B k).column n).append (N.network smy hN)).kernel
      ((early M π S hμ A m hq (N.network smx hN)).append (last π hr n)).kernel := by
  let W := before M π S hμ A m hq
  let V := switched (Side.classNoise π) hr
  have h₁ : Single (((upper M π S hμ B k).column n).append (N.network smy hN)).kernel
      (((step M π S hμ A m hq hr).column n).append (N.network smx hN)).kernel :=
    append_single (column_single (step_upper hμ hq hr h hk hz) n)
      (thinned N N hx hxy smy hN hN).left
  have h₂ : (((step M π S hμ A m hq hr).column n).append (N.network smx hN)).Iso
      (((W.column n).append (N.network smx hN)).append (V.column n)) :=
    ((Side.column_append W V n).symm.prod (Side.Iso.refl _)).trans (Side.Iso.rotate _ _ _)
  exact single_trans h₁ (iso_single h₂)

/-- Upper tails at one point of the path. -/
theorem high_tail [DecidableEq L] [NeZero n] {B : Messages L} {k : ℕ} (h : Coarser A B)
    (hk : m+1 ≤ k)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hz : r ≤ S.z) (hx : 0 ≤ x) (hxy : x ≤ y)
    (smx : Small (x/n) b) (smy : Small (y/n) b) (hN : ∀ a c, N.kernel a c ≤ b)
    (hF : ∀ f ∈ F, Supported f) (hη : 0 < η) (P : FiniteLaw (Labels n L)) :
    condition ((early M π S hμ A m hq (N.network smx hN)).append (last π hr n)).kernel
        (hit (High π A F η)) P ≤
      ∑ f ∈ F, 2*‖f‖/(η/2)*condition (((upper M π S hμ B k).column n).append
        (N.network smy hN)).kernel (hit fun P => A.ν.expect (fun z => f (joined π (A.w z)))+η/2 ≤
          Visibility.Star.eval (pull π f) (SBM.emp P)) P := by
  let J := ((early M π S hμ A m hq (N.network smx hN)).append (last π hr n)).kernel
  let c := fun f : C(Msg C,ℝ) => A.ν.expect (fun z => f (joined π (A.w z)))
  let G := fun (f : C(Msg C,ℝ)) (P : FiniteLaw (Labels n L)) =>
    Visibility.Star.eval (pull π f) (SBM.emp P)
  have hs := early_single (M := M) (π := π) (S := S) (hμ := hμ) (A := A) (m := m) (hq := hq)
    N h hk hr hz hx hxy smx smy hN
  have h₁ : condition J (hit (High π A F η)) P ≤
      condition J (fun Q => ∑ f ∈ F, hit (fun Q => c f+η/2+η/2 ≤ G f Q) Q) P := by
    refine condition_mono _ (fun Q => ?_) P
    have n₀ (f : C(Msg C,ℝ)) : 0 ≤ hit (fun Q => c f+η/2+η/2 ≤ G f Q) Q := (hit_mem _ _).1
    by_cases hQ : High π A F η Q
    · obtain ⟨f,hf,hl⟩ := hQ
      have e : hit (fun Q => c f+η/2+η/2 ≤ G f Q) Q = 1 := ite_eq_left (by
        dsimp only [G]
        rw [pull_emp]
        linarith)
      refine (hit_mem _ _).2.trans (e.symm.trans_le ?_)
      exact Finset.single_le_sum (f := fun f => hit (fun Q => c f+η/2+η/2 ≤ G f Q) Q)
        (fun f _ => n₀ f) hf
    · have e : hit (High π A F η) Q = 0 := ite_eq_right hQ
      rw [e]
      exact Finset.sum_nonneg fun f _ => n₀ f
  refine h₁.trans ((le_of_eq (expect_sum _ _ _)).trans (Finset.sum_le_sum fun f hf => ?_))
  have hb (v : Msg C) : |f v| ≤ ‖f‖ := f.norm_coe_le_norm v
  refine Single.tail_le hs (F := G f) (Bent.emp (pull_supported π (hF f hf))) (by positivity)
    (fun Q => ?_) (by positivity) P
  have h₂ : G f Q ≤ ‖f‖ := by
    dsimp only [G]
    rw [pull_emp]
    exact (expect_mono _ fun i => (le_abs_self _).trans (hb _)).trans_eq (expect_const _ _)
  have h₃ : -‖f‖ ≤ c f :=
    (expect_const A.ν (-‖f‖)).symm.trans_le (expect_mono _ fun z => (abs_le.mp (hb _)).1)
  linarith

/-- The distance to fixed class posteriors is a sum of squares. -/
theorem away_bent (V : Fin n → Msg C) : Bent fun Q : FiniteLaw (Labels n L) => away π V Q := by
  have h : (fun Q : FiniteLaw (Labels n L) => away π V Q) = fun Q => ∑ i, ∑ c,
      (Q.expect fun l => inClass π i c l-(V i).val c)^2 := by
    funext Q
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    rw [expect_sub,expect_const]
    rfl
  rw [h]
  exact Bent.sum _ fun i _ => Bent.sum _ fun c _ => Bent.square _

/-- The switched layer moves the posteriors hardly more often than the plain one. -/
theorem late_tail [NeZero n] (hδ : 0 < δ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (V : Fin n → Msg C)
    (Q : FiniteLaw (Labels n L)) :
    condition (last π hr n).kernel (hit fun Q' => δ*n < away π V Q') Q ≤
      4/δ*condition ((gate (Side.classNoise π) hr).column n).kernel
        (hit fun Q' => δ/4*n < away π V Q') Q := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : Single ((gate (Side.classNoise π) hr).column n).kernel (last π hr n).kernel :=
    column_single (switched_single _ hr hr le_rfl) n
  have h := hs.tail_le (away_bent (π := π) V) (b := δ/2*n) (ε := δ/2*n) (B := 2*n) (by positivity)
    (fun Q => (away_cap π V Q).trans (by have : 0 ≤ δ/2*n := by positivity
                                         linarith)) (by positivity) Q
  have e : 2*n/(δ/2*n) = 4/δ := by
    field_simp
    norm_num
  rw [e] at h
  have hit_mono {A B : FiniteLaw (Labels n L) → Prop} (h : ∀ Q, A Q → B Q) (Q) :
      hit A Q ≤ hit B Q := by
    by_cases hA : A Q
    · exact (le_of_eq (ite_eq_left hA)).trans (le_of_eq (ite_eq_left (h Q hA)).symm)
    · exact (le_of_eq (ite_eq_right hA)).trans (hit_mem _ _).1
  refine (condition_mono _ (hit_mono fun Q' hQ => ?_) Q).trans (h.trans ?_)
  · linarith
  · refine mul_le_mul_of_nonneg_left (condition_mono _ (hit_mono fun Q' hQ => ?_) Q) (by positivity)
    have := mul_pos hδ hn
    linarith

/-- The data before the last layer, in the form used by the stability theorem. -/
theorem early_full (G : Side (Labels n L) (Graph n)) (hG : G.kernel = N.channel x)
    (F : Eval (Labels n L)) (P : FiniteLaw (Labels n L)) :
    condition (early M π S hμ A m hq G).kernel F P =
      condition ((((switched (slot M hμ A) hq).append (bare M S hμ A m)).append
        (gate (Side.classNoise π) S.hz)).column n).kernel (condition (N.channel x) F) P := by
  have e : ((((switched (slot M hμ A) hq).append (bare M S hμ A m)).append
      (gate (Side.classNoise π) S.hz)).column n).Iso ((before M π S hμ A m hq).column n) :=
    (Side.Iso.assoc _ _ _).column n
  rw [e.condition_eq,← hG]
  exact Side.append_condition _ G P F

end tails

section information
variable {Y Z Y' : Type*} [Fintype Y] [Fintype Z] [Fintype Y'] {n : ℕ} {x y b : ℝ} (N : SBM L)
  [DecidableEq L]

theorem extra_eq (W : Side L Y) (V : Side L Z) (sm : Small (x/n) b) (hN : ∀ a c, N.kernel a c ≤ b) :
    W.extra V N x n = condition ((W.column n).append (N.network sm hN)).kernel (V.column n).info
      (N.iid n) := by
  rw [Side.extra,(W.append V).data_price N sm hN,W.data_price N sm hN,
    ← (W.layer N V sm hN).info_eq,Side.append_info,add_sub_cancel_left]
  rfl

/-- A layer adds more to richer data. -/
theorem extra_mono {W : Side L Y} {W' : Side L Y'} (V : Side L Z) (h : Single W.kernel W'.kernel)
    (hx : 0 ≤ x) (hxy : x ≤ y) (smx : Small (x/n) b) (smy : Small (y/n) b)
    (hN : ∀ a c, N.kernel a c ≤ b) : W'.extra V N x n ≤ W.extra V N y n := by
  rw [extra_eq N W' V smx hN,extra_eq N W V smy hN]
  exact (append_single (column_single h n) (thinned N N hx hxy smy hN hN).left).condition_le
    (Bent.info _) _

/-- What a layer adds to marks without a graph. -/
theorem extra_marks {W : Side L Y} {W' : Side L Y'} (V : Side L Z) (h : Single W.kernel W'.kernel)
    (sm : Small (x/n) b) (hN : ∀ a c, N.kernel a c ≤ b) :
    n*condition W'.kernel V.info N.prior ≤ W.extra V N x n := by
  have h₁ : n*condition W'.kernel V.info N.prior =
      condition (W'.column n).kernel (V.column n).info (N.iid n) := by
    have e₁ : ((W'.append V).column n).info (N.iid n) = n*(W'.append V).info N.prior :=
      (Rate.column_iid_info N _ n).trans (by rw [Side.cost_centre])
    have e₂ : (W'.column n).info (N.iid n) = n*W'.info N.prior :=
      (Rate.column_iid_info N _ n).trans (by rw [Side.cost_centre])
    rw [← (Side.column_append W' V n).info_eq,Side.append_info,Side.append_info,e₂] at e₁
    linarith
  rw [h₁,extra_eq N W V sm hN]
  refine Single.condition_le ?_ (Bent.info _) _
  exact single_trans (Through.fst (K' := (W.column n).kernel) (R' := (N.network sm hN).kernel)).left
    (column_single h n)

end information

end Route
end Visibility

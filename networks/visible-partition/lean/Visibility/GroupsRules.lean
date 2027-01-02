module
public import Visibility.GroupsGarble
public import Visibility.GroupsSkeleton

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The relative entropy spent along the path becomes smaller with fewer
observations and fewer edges, and is bounded at the start. -/

set_option linter.unusedSectionVars false

namespace Twin
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem iso_single {W : Side X Y} {V : Side X Z} (h : W.Iso V) : Single W.kernel V.kernel := by
  refine (Through.map (K' := W.kernel) (J' := V.kernel) h.e (fun x f => ?_) (fun x f => ?_)).left <;>
  · rw [expect,expect,← h.e.sum_comp]
    exact Finset.sum_congr rfl fun y _ => by rw [h.channel]

end Twin

namespace Route
open MarkFlow Marks Twin Split Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  {M : SBM L} {π : Grouping L C}

section channels
variable {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem column_single {W : Side L Y} {V : Side L Z} (h : Single W.kernel V.kernel) (n : ℕ) :
    Single (W.column n).kernel (V.column n).kernel :=
  (Through.pi fun i : Fin n => h.both.comp fun x : Labels n L => x i).left

theorem append_single {Y' Z' : Type*} [Fintype Y'] [Fintype Z'] {W : Side L Y} {V : Side L Z}
    {W' : Side L Y'} {V' : Side L Z'} (h : Single W.kernel V.kernel)
    (h' : Single W'.kernel V'.kernel) : Single (W.append W').kernel (V.append V').kernel :=
  (h.both.prod h'.both).left

theorem single_refl (W : Side L Y) : Single W.kernel W.kernel :=
  (Through.refl W.kernel W.kernel).left

theorem single_trans {K : L → FiniteLaw Y} {J : L → FiniteLaw Z} {U : Type*} [Fintype U]
    {R : L → FiniteLaw U} (h : Single K J) (h' : Single J R) : Single K R :=
  (h.both.trans h'.both).left

/-- Fewer slots. -/
theorem slots_drop (V : Side L Y) {m k : ℕ} (h : m ≤ k) :
    Single (Side.tensor fun _ : Fin k => V).kernel (Side.tensor fun _ : Fin m => V).kernel := by
  induction k, h using Nat.le_induction with
  | base => exact single_refl _
  | succ k _ ih =>
    refine single_trans (iso_single (Side.split_tensor fun _ : Fin (k+1) => V).symm) ?_
    exact single_trans (Through.snd (K := V.kernel) (K' := V.kernel)
      (R := (Side.tensor fun _ : Fin k => V).kernel)
      (R' := (Side.tensor fun _ : Fin k => V).kernel)).left ih

theorem slots_single {V : Side L Y} {V' : Side L Z} (h : Single V.kernel V'.kernel) (m : ℕ) :
    Single (Side.tensor fun _ : Fin m => V).kernel (Side.tensor fun _ : Fin m => V').kernel :=
  (Through.pi fun _ : Fin m => h.both).left

end channels

/-- Joining messages is a function of the marks shown. -/
theorem handful_coarser {A B : Messages L} (h : Coarser A B) {τ : ℝ} (hτ : 0 < τ) (K : Finset ℕ) :
    Single (handful M B.w K B.pos hτ).kernel (handful M A.w K A.pos hτ).kernel := by
  classical
  obtain ⟨g,hg⟩ := h
  let F := fun (a : L) (y : B.Z) => B.ν.weight y*M.field a (B.w y)
  have hF (a : L) (i : A.Z) : ∑ y, F a y*(if g y = i then 1 else 0) =
      A.ν.weight i*M.field a (A.w i) := by
    have h₁ (y : B.Z) : F a y*(if g y = i then 1 else 0) =
        ∑ l, M.kernel a l*(B.ν.weight y*(B.w y).val l*(if g y = i then 1 else 0)) := by
      simp only [F,SBM.field,linearTest,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h₁]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h₂ (l : L) : ∑ y, B.ν.weight y*(B.w y).val l*(if g y = i then 1 else 0) =
        A.ν.weight i*(A.w i).val l := by
      rw [← hg i l]
    simp only [h₂,SBM.field,linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hs (a : L) : strength M A.ν A.w a = strength M B.ν B.w a := by
    change ∑ i, A.ν.weight i*M.field a (A.w i) = ∑ y, F a y
    simp only [← hF]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by simp
  have hk (a : L) (k : ℕ) (f : (Fin k → A.Z) → ℝ) :
      ∑ z : Fin k → A.Z, (∏ i, A.ν.weight (z i)*M.field a (A.w (z i)))*f z =
        ∑ y : Fin k → B.Z, (∏ i, F a (y i))*f fun i => g (y i) := by
    have h₁ (z : Fin k → A.Z) : (∏ i, A.ν.weight (z i)*M.field a (A.w (z i))) =
        ∑ y : Fin k → B.Z, ∏ i, F a (y i)*(if g (y i) = z i then 1 else 0) := by
      simp only [← hF]
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
    simp only [h₁,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single fun i => g (y i)]
    · simp
    · intro z _ hz
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]),zero_mul]
    · simp
  let G : Shown K B.Z → Shown K A.Z := Option.map fun o => ⟨o.1,fun i => g (o.2 i)⟩
  have hm (a : L) (f : Shown K A.Z → ℝ) : ((handful M A.w K A.pos hτ).kernel a).expect f =
      ((handful M B.w K B.pos hτ).kernel a).expect fun o => f (G o) := by
    change (∑ o, chance A.ν τ K (fun z => M.field a (A.w z)) (strength M A.ν A.w a) o*f o) =
      ∑ o, chance B.ν τ K (fun z => M.field a (B.w z)) (strength M B.ν B.w a) o*f (G o)
    rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_sigma,Fintype.sum_sigma,hs]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h₁ := hk a k fun z => f (some ⟨k,z⟩)
    simp only [chance,mul_assoc,← Finset.mul_sum]
    congr 2
  exact (Through.map G hm hm).left

variable (M) in
/-- Fewer marks with coarser messages show less. -/
theorem bundle_fewer (S : Sizes) {μ : ℝ} (hμ : 0 < μ) {A B : Messages L} {m k : ℕ}
    (h : Coarser A B) (hm : m ≤ k) :
    Single (bundle M π S hμ B k).kernel (bundle M π S hμ A m).kernel := by
  refine append_single (append_single (handful_coarser h S.hθ _) ?_) (single_refl _)
  exact single_trans (slots_drop _ hm) (slots_single (handful_coarser h hμ _) m)

section spent
variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n : ℕ} {z r d b : ℝ}

/-- One thickness of the layer, as one experiment. -/
theorem thin_cost (hr : r ∈ Set.Ioo (0:ℝ) 1) (A : Side (Labels n L) Y)
    (G G' : Side (Labels n L) Z) (P : FiniteLaw (Labels n L)) :
    thin π r (twin A.kernel A.kernel (cost G.kernel G'.kernel)) P P =
      cost (((mixed (fun j : Fin n => pin π j) (p := fun _ => r) fun _ => hr).append A).append G).kernel
        (((mixed (fun j : Fin n => pin π j) (p := fun _ => r) fun _ => hr).append A).append G').kernel
          P P := by
  rw [cost_append,cost_self,zero_add,twin_append,mixed_twin]
  rfl

theorem spent_eq (W : Side L Y) (z x : ℝ) (n : ℕ) : spent M π W z x n =
    ∫ r in (z/2)..z, thin π r (twin (W.column n).kernel (W.column n).kernel
      (cost (M.channel x) ((M.flatten π).channel x))) (M.iid n) (M.iid n) :=
  twin_window π (W.column n) (W.column n) _ _ _

/-- Less to see and fewer edges. -/
theorem spent_mono (hz : z ∈ Set.Ioo (0:ℝ) 1) {W : Side L Y} {V : Side L Z}
    (h : Single W.kernel V.kernel) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (sm : Small (y/n) b)
    (hm : ∀ a c, M.kernel a c ≤ b) (hw : ∀ a c, (M.quotient π).kernel a c ≤ b) :
    spent M π V z x n ≤ spent M π W z y n := by
  have hn : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := sm.pos
      rw [h] at this
      simp at this
    · exact Nat.cast_pos.mpr h
  have sm' : Small (x/n) b := sm.reduce (div_pos hx hn) (div_le_div_of_nonneg_right hxy hn.le)
  rw [spent_eq,spent_eq]
  refine intervalIntegral.integral_mono_on (by linarith [hz.1]) (thin_integrable π _ _ _ _ _)
    (thin_integrable π _ _ _ _ _) fun r hr => ?_
  have hr' : r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1,hz.1],hr.2.trans_lt hz.2⟩
  have e₁ := thin_cost (π := π) hr' (V.column n) (M.network sm' hm)
    ((M.flatten π).network sm' fun a c => hw (π.val a) (π.val c)) (M.iid n)
  have e₂ := thin_cost (π := π) hr' (W.column n) (M.network sm hm)
    ((M.flatten π).network sm fun a c => hw (π.val a) (π.val c)) (M.iid n)
  refine (le_of_eq e₁).trans (le_trans ?_ (le_of_eq e₂.symm))
  refine Through.cost_le ?_ _ _
  exact ((Through.refl _ _).prod (column_single h n).both).prod
    (thinned M (M.flatten π) hx.le hxy sm hm fun a c => hw (π.val a) (π.val c))

end spent

section start
variable {n : ℕ} {t d b : ℝ}

/-- The relative entropy of two coins of comparable rates. -/
theorem coin_gap {p q : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/2)) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) :
    Pin.KL (coin p) (coin q) ≤ 2*(p-q)^2/q := by
  have h₁ : clip p = p := clip_eq hp.1.le (by linarith [hp.2])
  have h₂ : clip q = q := clip_eq hq.1.le (by linarith [hq.2])
  have hp' : 0 < 1-p := by linarith [hp.2]
  have hq' : 0 < 1-q := by linarith [hq.2]
  unfold Pin.KL expect
  rw [Fintype.sum_bool]
  simp only [coin,h₁,h₂,↓reduceIte,Bool.false_eq_true]
  have e₁ : p*Real.log (p/q) ≤ p*(p/q-1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp.1 hq.1)) hp.1.le
  have e₂ : (1-p)*Real.log ((1-p)/(1-q)) ≤ (1-p)*((1-p)/(1-q)-1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp' hq')) hp'.le
  have e₃ : p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) = (p-q)^2/q+(p-q)^2/(1-q) := by
    have := hq.1.ne'
    have := hq'.ne'
    field_simp
    ring
  have e₄ : (p-q)^2/(1-q) ≤ (p-q)^2/q :=
    div_le_div_of_nonneg_left (sq_nonneg _) hq.1 (by linarith [hq.2])
  have e₅ : 2*(p-q)^2/q = (p-q)^2/q+(p-q)^2/q := by ring
  linarith

/-- The relative entropy of a mixture is at most the mean relative entropy. -/
theorem mixture_gap {X Y : Type*} [Fintype X] [Fintype Y] (W W' : Side X Y) (P : FiniteLaw X) :
    cost W.kernel W'.kernel P P ≤ P.expect fun x => Pin.KL (W.kernel x) (W'.kernel x) := by
  have h (y : Y) : (P.output W.kernel).weight y*
      Real.log ((P.output W.kernel).weight y/(P.output W'.kernel).weight y) ≤
      P.expect fun x => (W.kernel x).weight y*
        Real.log ((W.kernel x).weight y/(W'.kernel x).weight y) := by
    have p₁ := W.output_pos P y
    have p₂ := W'.output_pos P y
    let c := (P.output W.kernel).weight y/(P.output W'.kernel).weight y
    have hc : 0 < c := div_pos p₁ p₂
    have h₁ (x : X) : (W.kernel x).weight y*Real.log c+((W.kernel x).weight y-
        c*(W'.kernel x).weight y) ≤ (W.kernel x).weight y*
          Real.log ((W.kernel x).weight y/(W'.kernel x).weight y) := by
      have q₁ := W.positive x y
      have q₂ := W'.positive x y
      have h₂ := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc q₂) q₁)
      rw [Real.log_div (mul_pos hc q₂).ne' q₁.ne',Real.log_mul hc.ne' q₂.ne'] at h₂
      rw [Real.log_div q₁.ne' q₂.ne']
      have h₃ := mul_le_mul_of_nonneg_left h₂ q₁.le
      have e : (W.kernel x).weight y*(c*(W'.kernel x).weight y/(W.kernel x).weight y-1) =
          c*(W'.kernel x).weight y-(W.kernel x).weight y := by field_simp
      rw [e] at h₃
      linarith
    have h₂ := P.expect_mono h₁
    rw [expect_add,expect_mul_right,expect_sub,expect_mul_left] at h₂
    change (P.output W.kernel).weight y*Real.log c+((P.output W.kernel).weight y-
      c*(P.output W'.kernel).weight y) ≤ _ at h₂
    rw [div_mul_cancel₀ _ p₂.ne',sub_self,add_zero] at h₂
    exact h₂
  have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y
  rw [← expect_fintype_sum] at hs
  exact hs

theorem graph_gap [NeZero n] (hd : 0 < d) (sm : Small (t/n) b)
    (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b)
    (P : FiniteLaw (Labels n L)) :
    cost (M.channel (n := n) t) ((M.flatten π).channel t) P P ≤ 2*b^2/d*(n*t) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hb := sm.hpos
  have ht := sm.pos
  let G := M.network sm fun a c => (hm a c).2
  let G' := (M.flatten π).network sm fun a c => (hw (π.val a) (π.val c)).2
  refine (mixture_gap G G' P).trans ((P.expect_mono fun x => ?_).trans_eq (P.expect_const _))
  have rate (N : SBM L) (hN : ∀ a c, N.kernel a c ∈ Set.Icc d b) (e : Edge n) :
      N.rate t x e = t/n*N.kernel (x e.val.1) (x e.val.2) ∧ N.rate t x e ∈ Set.Ioc (0:ℝ) (1/2) := by
    have h₁ : N.rate t x e = t/n*N.kernel (x e.val.1) (x e.val.2) := by
      unfold Model.rate
      ring
    exact ⟨h₁,h₁ ▸ ⟨mul_pos ht (hd.trans_le (hN _ _).1),sm.bound (hN _ _).2⟩⟩
  have h₁ : Pin.KL (G.kernel x) (G'.kernel x) =
      ∑ e, Pin.KL (coin (M.rate t x e)) (coin ((M.flatten π).rate t x e)) := by
    refine Rate.product_KL _ _ (fun e y => ?_) fun e y => ?_
    · have h := (rate M hm e).2
      cases y <;> simp only [coin,Bool.false_eq_true,↓reduceIte,
        clip_eq h.1.le (by linarith [h.2] : M.rate t x e ≤ 1)] <;> linarith [h.1,h.2]
    · have h := (rate (M.flatten π) (fun a c => hw (π.val a) (π.val c)) e).2
      cases y <;> simp only [coin,Bool.false_eq_true,↓reduceIte,
        clip_eq h.1.le (by linarith [h.2] : (M.flatten π).rate t x e ≤ 1)] <;> linarith [h.1,h.2]
  rw [h₁]
  have h₂ (e : Edge n) : Pin.KL (coin (M.rate t x e)) (coin ((M.flatten π).rate t x e)) ≤
      2*b^2/d*(t/n) := by
    obtain ⟨e₁,r₁⟩ := rate M hm e
    obtain ⟨e₂,r₂⟩ := rate (M.flatten π) (fun a c => hw (π.val a) (π.val c)) e
    refine (coin_gap r₁ r₂).trans ?_
    have k₁ := hm (x e.val.1) (x e.val.2)
    have k₂ : (M.flatten π).kernel (x e.val.1) (x e.val.2) ∈ Set.Icc d b := hw _ _
    rw [e₁,e₂]
    generalize M.kernel (x e.val.1) (x e.val.2) = u at k₁
    generalize (M.flatten π).kernel (x e.val.1) (x e.val.2) = v at k₂
    have hv : 0 < v := hd.trans_le k₂.1
    have e₃ : 2*(t/n*u-t/n*v)^2/(t/n*v) = t/n*(2*((u-v)^2/v)) := by
      field_simp
    rw [e₃]
    have h₃ : (u-v)^2/v ≤ b^2/d := by
      apply div_le_div₀ (sq_nonneg b) _ hd k₂.1
      apply sq_le_sq' <;> linarith [k₁.1,k₁.2,k₂.1,k₂.2]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)) ht.le
    exact this.trans_eq (by ring)
  refine (Finset.sum_le_sum fun e _ => h₂ e).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h₃ := mul_le_mul_of_nonneg_right (Rate.edge_square n)
    (show 0 ≤ 2*b^2/d*(t/n) by positivity)
  refine h₃.trans_eq ?_
  field_simp

end start

theorem small_near {b X : ℝ} (hb : 1 ≤ b) (hX : 0 ≤ X) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ ∀ x ∈ Set.Icc 0 X, Small ((x+1/n)/n) b := by
  filter_upwards [SBM.small_eventually (show 0 < X+1 by linarith) hb] with n hn
  refine ⟨hn.1,fun x hx => hn.2.reduce (div_pos (by have := hx.1; have := hn.1; positivity) hn.1) ?_⟩
  refine div_le_div_of_nonneg_right ?_ hn.1.le
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.cast_pos.mp hn.1
  have : 1/(n:ℝ) ≤ 1 := (div_le_one hn.1).mpr h₁
  linarith [hx.2]

variable (M π) in
/-- The three rules of the path. -/
theorem rules : Rules M π := by
  obtain ⟨d₁,b₁,hd₁,hb₁,hw₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,hd₂,hb₂,hw₂⟩ := (M.quotient π).two_sided_bound
  let d := min d₁ d₂
  let b := max b₁ b₂
  have hd : 0 < d := lt_min hd₁ hd₂
  have hb : 1 ≤ b := hb₁.trans (le_max_left _ _)
  have hm (a c) : M.kernel a c ∈ Set.Icc d b :=
    ⟨(min_le_left _ _).trans (hw₁ a c).1,(hw₁ a c).2.trans (le_max_left _ _)⟩
  have hw (a c) : (M.quotient π).kernel a c ∈ Set.Icc d b :=
    ⟨(min_le_right _ _).trans (hw₂ a c).1,(hw₂ a c).2.trans (le_max_right _ _)⟩
  refine ⟨fun S μ hμ A m => ?_,fun S μ hμ A B m k x hx h hm' hk => ?_,
    fun S μ hμ A m x y hx hxy hk => ?_⟩
  · refine ⟨S.z/2*(2*b^2/d),?_⟩
    filter_upwards [small_near hb le_rfl] with n hn _
    have sm := hn.2 0 ⟨le_rfl,le_rfl⟩
    have h (P : FiniteLaw (Labels n L)) : cost (M.channel (n := n) (0+1/(n:ℝ)))
        ((M.flatten π).channel (0+1/n)) P P ≤ 2*b^2/d := by
      refine (graph_gap hd sm hm hw P).trans_eq ?_
      have := hn.1.ne'
      field_simp
      ring
    let W := (bundle M π S hμ A m).column n
    change twin W.kernel W.kernel (window π S.z _) (M.iid n) (M.iid n) ≤ _
    rw [twin_window π W W]
    refine (intervalIntegral.integral_mono_on (by linarith [S.hz.1]) (thin_integrable π _ _ _ _ _)
      (thin_integrable π (fun _ _ => 2*b^2/d) _ _ _ _) fun r _ => ?_).trans_eq
        (window_const π _ (M.iid n) (M.iid n))
    exact averaged_diag_mono _ _ (fun P => (twin_diag_mono _ h P).trans_eq
      (twin_const _ _ P P _)) _
  · obtain ⟨B₀,hk⟩ := hk
    refine ⟨B₀,?_⟩
    filter_upwards [hk,small_near hb hx] with n hn hs _
    refine (spent_mono S.hz (bundle_fewer M S hμ h hm') ?_ le_rfl (hs.2 x ⟨hx,le_rfl⟩)
      (fun a c => (hm a c).2) fun a c => (hw a c).2).trans hn
    have := hs.1
    positivity
  · obtain ⟨B₀,hk⟩ := hk
    refine ⟨B₀,?_⟩
    filter_upwards [hk,small_near hb (hx.trans hxy)] with n hn hs _
    refine (spent_mono S.hz (single_refl _) ?_ (by linarith) (hs.2 y ⟨hx.trans hxy,le_rfl⟩)
      (fun a c => (hm a c).2) fun a c => (hw a c).2).trans hn
    have := hs.1
    positivity

/-- The graphs alone cost less than all observations. -/
theorem graph_le_spent {n : ℕ} {z x b : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) {Y : Type*} [Fintype Y]
    (W : Side L Y) (sm : Small (x/n) b) (hm : ∀ a c, M.kernel a c ≤ b)
    (hw : ∀ a c, (M.quotient π).kernel a c ≤ b) :
    z/2*cost (M.channel (n := n) x) ((M.flatten π).channel x) (M.iid n) (M.iid n) ≤
      spent M π W z x n := by
  let G := M.network sm hm
  let G' := (M.flatten π).network sm fun a c => hw (π.val a) (π.val c)
  rw [spent_eq]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := z/2) (b := z)
    (f := fun _ => cost (M.channel (n := n) x) ((M.flatten π).channel x) (M.iid n) (M.iid n))
    (g := fun r => thin π r (twin (W.column n).kernel (W.column n).kernel
      (cost (M.channel x) ((M.flatten π).channel x))) (M.iid n) (M.iid n))
    (by linarith [hz.1]) (continuous_const.intervalIntegrable _ _)
    (thin_integrable π _ _ _ _ _) fun r hr => ?_
  · refine le_trans (le_of_eq ?_) h
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hr' : r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1,hz.1],hr.2.trans_lt hz.2⟩
  refine le_trans ?_ (le_of_eq (thin_cost (π := π) hr' (W.column n) G G' (M.iid n)).symm)
  exact Through.cost_le (W := ((mixed (fun j : Fin n => pin π j) (p := fun _ => r)
    fun _ => hr').append (W.column n)).append G) (W' := ((mixed (fun j : Fin n => pin π j)
      (p := fun _ => r) fun _ => hr').append (W.column n)).append G') (G := G) (G' := G')
    Through.snd (M.iid n) (M.iid n)

/-- What is kept at the end bounds the relative entropy of the two graph laws. -/
theorem finish {Y : Type*} [Fintype Y] {W : Side L Y} {z s : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0 < s) (hk : Kept M π W z s) :
    BoundedKL (observe M s) (observe (M.quotient π) s) := by
  obtain ⟨d₁,b₁,hd₁,hb₁,hw₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,hd₂,hb₂,hw₂⟩ := (M.quotient π).two_sided_bound
  let b := max b₁ b₂
  have hb : 1 ≤ b := hb₁.trans (le_max_left _ _)
  have hm (a c) : M.kernel a c ≤ b := (hw₁ a c).2.trans (le_max_left _ _)
  have hw (a c) : (M.quotient π).kernel a c ≤ b := (hw₂ a c).2.trans (le_max_right _ _)
  obtain ⟨B,hk⟩ := hk
  refine ⟨2/z*max B 0,by have := hz.1; positivity,?_⟩
  filter_upwards [hk,small_near hb hs.le] with n hn hs'
  have : NeZero n := ⟨fun h => by have := hs'.1; rw [h] at this; simp at this⟩
  have sm := hs'.2 s ⟨hs.le,le_rfl⟩
  have hle : s ≤ s+1/(n:ℝ) := by have := hs'.1; linarith [(by positivity : 0 ≤ 1/(n:ℝ))]
  have sm' : Small (s/n) b := sm.reduce (div_pos hs hs'.1)
    (div_le_div_of_nonneg_right hle hs'.1.le)
  let G := M.network sm hm
  let G' := (M.flatten π).network sm fun a c => hw (π.val a) (π.val c)
  let H := M.network sm' hm
  let H' := (M.flatten π).network sm' fun a c => hw (π.val a) (π.val c)
  have h₁ := Through.cost_le (W := G) (W' := G') (G := H) (G' := H')
    (thinned M (M.flatten π) hs.le hle sm hm fun a c => hw (π.val a) (π.val c)) (M.iid n) (M.iid n)
  have h₂ := (graph_le_spent hz W sm hm hw).trans hn
  have he : observe (M.quotient π) s n = (M.iid n).output H'.kernel := (M.flatten_law π s n).symm
  refine ⟨H.output_pos (M.iid n),?_,?_⟩
  · rw [he]
    exact H'.output_pos (M.iid n)
  rw [he]
  refine h₁.trans ?_
  have hz₀ := hz.1
  have h₃ : z/2*cost G.kernel G'.kernel (M.iid n) (M.iid n) ≤ max B 0 := h₂.trans (le_max_left _ _)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2/z by positivity)
  rw [← mul_assoc,show 2/z*(z/2) = 1 by field_simp,one_mul] at h₄
  exact h₄

end Route
end Visibility

module
public import Visibility.GroupsBundle
public import Visibility.Thinning

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! An experiment seen through noise shows less: relative entropies and the means
of convex functionals of the posterior become smaller. -/

set_option linter.unusedSectionVars false

namespace Twin
open Pin Real Astra.Binary
variable {X Y Z U V : Type*} [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]

open scoped Classical in
/-- All mass at one outcome. -/
def point (z : Z) : FiniteLaw Z where
  weight y := if y = z then 1 else 0
  nonneg y := by split <;> norm_num
  total := by simp

theorem point_expect (z : Z) (f : Z → ℝ) : (point z).expect f = f z := by
  classical
  simp [expect,point]

/-- The second experiment is the first one seen through noise. -/
def Single (K : X → FiniteLaw Y) (J : X → FiniteLaw Z) : Prop :=
  ∃ N : Y → FiniteLaw Z, ∀ x, J x = (K x).output N

/-- Two experiments are seen through the same noise. -/
def Through (K K' : X → FiniteLaw Y) (J J' : X → FiniteLaw Z) : Prop :=
  ∃ N : Y → FiniteLaw Z, (∀ x, J x = (K x).output N) ∧ ∀ x, J' x = (K' x).output N

variable {K K' : X → FiniteLaw Y} {J J' : X → FiniteLaw Z} {R R' : X → FiniteLaw U}
  {S S' : X → FiniteLaw V}

theorem Through.left (h : Through K K' J J') : Single K J := ⟨h.choose,h.choose_spec.1⟩

theorem Through.right (h : Through K K' J J') : Single K' J' := ⟨h.choose,h.choose_spec.2⟩

theorem Single.both (h : Single K J) : Through K K J J :=
  ⟨h.choose,h.choose_spec,h.choose_spec⟩

theorem output_point (p : FiniteLaw Y) : p.output point = p := by
  classical
  apply weights_ext
  intro y
  change p.expect (fun z => if y = z then 1 else 0) = _
  simp [expect]

theorem Through.refl (K K' : X → FiniteLaw Y) : Through K K' K K' :=
  ⟨point,fun _ => (output_point _).symm,fun _ => (output_point _).symm⟩

theorem Through.trans (h : Through K K' J J') (h' : Through J J' R R') : Through K K' R R' := by
  obtain ⟨N,h₁,h₂⟩ := h
  obtain ⟨N',h₁',h₂'⟩ := h'
  refine ⟨fun y => (N y).output N',fun x => ?_,fun x => ?_⟩
  · rw [h₁',h₁,output_assoc]
  · rw [h₂',h₂,output_assoc]

/-- A function of the outcome. -/
theorem Through.map (g : Y → Z) (h₁ : ∀ x f, (J x).expect f = (K x).expect fun y => f (g y))
    (h₂ : ∀ x f, (J' x).expect f = (K' x).expect fun y => f (g y)) : Through K K' J J' := by
  classical
  have h (p : FiniteLaw Y) (q : FiniteLaw Z) (h : ∀ f, q.expect f = p.expect fun y => f (g y)) :
      q = p.output fun y => point (g y) := by
    apply weights_ext
    intro z
    have := h fun y => if z = y then 1 else 0
    simp only [expect,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at this
    rw [this]
    change _ = ∑ y, p.weight y*(if z = g y then 1 else 0)
    exact Finset.sum_congr rfl fun y _ => by split <;> simp
  exact ⟨fun y => point (g y),fun x => h _ _ (h₁ x),fun x => h _ _ (h₂ x)⟩

theorem Through.prod (h : Through K K' J J') (h' : Through R R' S S') :
    Through (fun x => (K x).bind fun _ => R x) (fun x => (K' x).bind fun _ => R' x)
      (fun x => (J x).bind fun _ => S x) (fun x => (J' x).bind fun _ => S' x) := by
  obtain ⟨N,h₁,h₂⟩ := h
  obtain ⟨N',h₁',h₂'⟩ := h'
  have e (p : FiniteLaw Y) (q : FiniteLaw U) : ((p.output N).bind fun _ => q.output N') =
      (p.bind fun _ => q).output fun y => (N y.1).bind fun _ => N' y.2 := by
    apply weights_ext
    intro z
    change (∑ y, p.weight y*(N y).weight z.1)*(∑ u, q.weight u*(N' u).weight z.2) =
      ∑ y : Y × U, p.weight y.1*q.weight y.2*((N y.1).weight z.1*(N' y.2).weight z.2)
    rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by ring
  refine ⟨fun y => (N y.1).bind fun _ => N' y.2,fun x => ?_,fun x => ?_⟩
  · dsimp only
    rw [h₁,h₁',e]
  · dsimp only
    rw [h₂,h₂',e]

theorem Through.fst : Through (fun x => (K x).bind fun _ => R x)
    (fun x => (K' x).bind fun _ => R' x) K K' :=
  Through.map Prod.fst (fun x f => by rw [expect_bind]; simp) (fun x f => by rw [expect_bind]; simp)

theorem Through.snd : Through (fun x => (K x).bind fun _ => R x)
    (fun x => (K' x).bind fun _ => R' x) R R' :=
  Through.map Prod.snd (fun x f => by rw [expect_bind]; simp) (fun x f => by rw [expect_bind]; simp)

theorem Through.swap : Through (fun x => (K x).bind fun _ => R x)
    (fun x => (K' x).bind fun _ => R' x) (fun x => (R x).bind fun _ => K x)
    (fun x => (R' x).bind fun _ => K' x) := by
  refine Through.map Prod.swap (fun x f => ?_) (fun x f => ?_)
  · rw [expect_bind,expect_bind,swap_expect]; rfl
  · rw [expect_bind,expect_bind,swap_expect]; rfl

theorem Through.assoc : Through (fun x => ((K x).bind fun _ => J x).bind fun _ => R x)
    (fun x => ((K' x).bind fun _ => J' x).bind fun _ => R' x)
    (fun x => (K x).bind fun _ => (J x).bind fun _ => R x)
    (fun x => (K' x).bind fun _ => (J' x).bind fun _ => R' x) := by
  refine Through.map (Equiv.prodAssoc _ _ _) (fun x f => ?_) (fun x f => ?_)
  · rw [expect_bind,expect_bind,expect_bind]; simp only [expect_bind]; rfl
  · rw [expect_bind,expect_bind,expect_bind]; simp only [expect_bind]; rfl

theorem Through.assoc' : Through (fun x => (K x).bind fun _ => (J x).bind fun _ => R x)
    (fun x => (K' x).bind fun _ => (J' x).bind fun _ => R' x)
    (fun x => ((K x).bind fun _ => J x).bind fun _ => R x)
    (fun x => ((K' x).bind fun _ => J' x).bind fun _ => R' x) := by
  refine Through.map (Equiv.prodAssoc _ _ _).symm (fun x f => ?_) (fun x f => ?_)
  · rw [expect_bind,expect_bind,expect_bind]; simp only [expect_bind]; rfl
  · rw [expect_bind,expect_bind,expect_bind]; simp only [expect_bind]; rfl

/-- Independent coordinates, each seen through its own noise. -/
theorem Through.pi {I : Type*} [Fintype I] [DecidableEq I] {Y Z : I → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)] {K K' : (i : I) → X → FiniteLaw (Y i)}
    {J J' : (i : I) → X → FiniteLaw (Z i)} (h : ∀ i, Through (K i) (K' i) (J i) (J' i)) :
    Through (fun x => FiniteLaw.pi fun i => K i x) (fun x => FiniteLaw.pi fun i => K' i x)
      (fun x => FiniteLaw.pi fun i => J i x) (fun x => FiniteLaw.pi fun i => J' i x) := by
  choose N h₁ h₂ using h
  have e (p : (i : I) → FiniteLaw (Y i)) : (FiniteLaw.pi fun i => (p i).output (N i)) =
      (FiniteLaw.pi p).output fun y => FiniteLaw.pi fun i => N i (y i) := by
    apply weights_ext
    intro z
    exact (expect_pi_product p fun i y => (N i y).weight (z i)).symm
  refine ⟨fun y => FiniteLaw.pi fun i => N i (y i),fun x => ?_,fun x => ?_⟩
  · dsimp only
    rw [← e]
    exact congrArg _ (funext fun i => h₁ i x)
  · dsimp only
    rw [← e]
    exact congrArg _ (funext fun i => h₂ i x)

/-- Composition with a map of the state. -/
theorem Through.comp {X' : Type*} (h : Through K K' J J') (g : X' → X) :
    Through (fun x => K (g x)) (fun x => K' (g x)) (fun x => J (g x)) (fun x => J' (g x)) :=
  ⟨h.choose,fun x => h.choose_spec.1 (g x),fun x => h.choose_spec.2 (g x)⟩

section kl
variable [Fintype X]

/-- Data processing for the relative entropy of two models. -/
theorem Through.cost_le {W W' : Side X Y} {G G' : Side X Z}
    (h : Through W.kernel W'.kernel G.kernel G'.kernel) (P Q : FiniteLaw X) :
    cost G.kernel G'.kernel P Q ≤ cost W.kernel W'.kernel P Q := by
  obtain ⟨N,h₁,h₂⟩ := h
  have e₁ : P.output G.kernel = (P.output W.kernel).output N := by
    rw [output_assoc]
    exact congrArg _ (funext h₁)
  have e₂ : Q.output G'.kernel = (Q.output W'.kernel).output N := by
    rw [output_assoc]
    exact congrArg _ (funext h₂)
  have p₁ := G.output_pos P
  have p₂ := G'.output_pos Q
  rw [e₁] at p₁
  rw [e₂] at p₂
  rw [cost,e₁,e₂]
  exact kl_output (W.output_pos P) (W'.output_pos Q) N p₁ p₂

end kl

section bent
variable [Fintype X]

/-- A functional with a supporting mean at every law. -/
def Bent (F : Eval X) : Prop :=
  ∀ P : FiniteLaw X, ∃ c : X → ℝ, F P = P.expect c ∧ ∀ Q : FiniteLaw X, Q.expect c ≤ F Q

theorem weigh (P : FiniteLaw X) (K : X → FiniteLaw Y) (y : Y) (f : X → ℝ) :
    (P.output K).weight y*(P.posterior K y).expect f = P.expect fun x => f x*(K x).weight y := by
  rw [expect,Finset.mul_sum,expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,bayes]
  ring

/-- Noise lowers the mean of a convex functional of the posterior. -/
theorem Single.condition_le (h : Single K J) {F : Eval X} (hF : Bent F) (P : FiniteLaw X) :
    condition J F P ≤ condition K F P := by
  obtain ⟨N,h⟩ := h
  choose c he hc using fun z => hF (P.posterior J z)
  have h₁ (z : Z) : (P.output J).weight z*F (P.posterior J z) ≤
      ∑ y, (N y).weight z*((P.output K).weight y*F (P.posterior K y)) := by
    rw [he,weigh]
    have e : P.expect (fun x => c z x*(J x).weight z) =
        ∑ y, (N y).weight z*((P.output K).weight y*(P.posterior K y).expect (c z)) := by
      have (x : X) : c z x*(J x).weight z = ∑ y, (N y).weight z*(c z x*(K x).weight y) := by
        rw [h]
        change c z x*(∑ y, (K x).weight y*(N y).weight z) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp only [this,expect_fintype_sum,expect_mul_left,weigh]
    rw [e]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((N y).nonneg z)
    exact mul_le_mul_of_nonneg_left (hc z _) ((P.output K).nonneg y)
  have h₂ := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h₁ z
  refine h₂.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul,(N y).total,one_mul]

theorem Bent.sum {I : Type*} (s : Finset I) {F : I → Eval X} (h : ∀ i ∈ s, Bent (F i)) :
    Bent fun P => ∑ i ∈ s, F i P := by
  classical
  intro P
  choose c hc using fun i => show ∃ c : X → ℝ, i ∈ s → F i P = P.expect c ∧
    ∀ Q : FiniteLaw X, Q.expect c ≤ F i Q from by
      by_cases hi : i ∈ s
      · obtain ⟨c,hc⟩ := h i hi P
        exact ⟨c,fun _ => hc⟩
      · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  refine ⟨fun x => ∑ i ∈ s, c i x,?_,fun Q => ?_⟩
  · rw [expect_sum]
    exact Finset.sum_congr rfl fun i hi => (hc i hi).1
  · rw [expect_sum]
    exact Finset.sum_le_sum fun i hi => (hc i hi).2 Q

theorem Bent.mul {F : Eval X} (h : Bent F) {a : ℝ} (ha : 0 ≤ a) : Bent fun P => a*F P := by
  intro P
  obtain ⟨c,he,hc⟩ := h P
  refine ⟨fun x => a*c x,?_,fun Q => ?_⟩
  · dsimp only
    rw [expect_mul_left,he]
  · rw [expect_mul_left]
    exact mul_le_mul_of_nonneg_left (hc Q) ha

theorem Bent.square (f : X → ℝ) : Bent fun P => (P.expect f)^2 := by
  intro P
  refine ⟨fun x => 2*P.expect f*f x-(P.expect f)^2,?_,fun Q => ?_⟩
  · rw [expect_sub,expect_mul_left,expect_const]
    ring
  · rw [expect_sub,expect_mul_left,expect_const]
    nlinarith [sq_nonneg (Q.expect f-P.expect f)]

/-- The part above a level. -/
theorem Bent.above {F : Eval X} (h : Bent F) (b : ℝ) : Bent fun P => max (F P-b) 0 := by
  intro P
  obtain ⟨c,he,hc⟩ := h P
  rcases le_total (F P-b) 0 with h₁ | h₁
  · exact ⟨fun _ => 0,by dsimp only; rw [max_eq_right h₁,expect_const],fun Q => by
      rw [expect_const]
      exact le_max_right _ _⟩
  · refine ⟨fun x => c x-b,?_,fun Q => ?_⟩
    · dsimp only
      rw [max_eq_left h₁,expect_sub,expect_const,he]
    · rw [expect_sub,expect_const]
      exact (sub_le_sub_right (hc Q) b).trans (le_max_left _ _)

/-- Noise hardly raises the chance that a convex functional is large. -/
theorem Single.tail_le (h : Single K J) {F : Eval X} (hF : Bent F) {b B ε : ℝ} (hε : 0 < ε)
    (hB : ∀ Q, F Q ≤ b+B) (hB₀ : 0 ≤ B) (P : FiniteLaw X) :
    condition J (hit fun Q => b+ε ≤ F Q) P ≤ B/ε*condition K (hit fun Q => b ≤ F Q) P := by
  have h₁ : ε*condition J (hit fun Q => b+ε ≤ F Q) P ≤
      condition J (fun Q => max (F Q-b) 0) P := by
    rw [condition,← expect_mul_left]
    refine expect_mono _ fun z => ?_
    unfold hit
    split
    · rename_i hz
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [mul_zero]
      exact le_max_right _ _
  have h₂ := h.condition_le (hF.above b) P
  have h₃ : condition K (fun Q => max (F Q-b) 0) P ≤ B*condition K (hit fun Q => b ≤ F Q) P := by
    rw [condition,condition,← expect_mul_left]
    refine expect_mono _ fun y => ?_
    unfold hit
    split
    · rw [mul_one]
      exact max_le (by linarith [hB (P.posterior K y)]) hB₀
    · rename_i hy
      rw [mul_zero]
      exact max_le (by linarith) le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀' hε]
  exact h₁.trans (h₂.trans h₃)

/-- The information of any channel. -/
theorem Bent.info {Y : Type*} [Fintype Y] (W : Side X Y) : Bent W.info := by
  intro P
  refine ⟨fun x => (W.kernel x).expect fun y =>
    log ((P.output W.kernel).weight y/W.base.weight y),?_,fun Q => ?_⟩
  · rw [← output_expect]
    rfl
  · rw [← output_expect]
    have h₁ : (Q.output W.kernel).expect (fun y => log ((P.output W.kernel).weight y/W.base.weight y)) =
        W.info Q-KL (Q.output W.kernel) (P.output W.kernel) := by
      change _ = (Q.output W.kernel).expect _-(Q.output W.kernel).expect _
      rw [← expect_sub]
      refine expect_congr _ fun y => ?_
      have p₁ := (W.output_pos P y).ne'
      have p₂ := (W.output_pos Q y).ne'
      have p₃ := (W.full y).ne'
      rw [log_div p₁ p₃,log_div p₂ p₃,log_div p₂ p₁]
      ring
    rw [h₁]
    linarith [kl_nonneg (W.output_pos Q) (W.output_pos P)]

/-- The mean of a convex function over the messages of all vertices. -/
theorem Bent.emp {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n] {f : C(Msg L,ℝ)}
    (hf : Supported f) : Bent fun P : FiniteLaw (Labels n L) => Visibility.Star.eval f (SBM.emp P) := by
  intro P
  choose c he hc using fun i : Fin n => hf.2 (Pin.message P (SBM.labelsAt n i))
  have h (Q : FiniteLaw (Labels n L)) : Visibility.Star.eval f (SBM.emp Q) =
      (uniform (Fin n)).expect fun i => f (Pin.message Q (SBM.labelsAt n i)) :=
    empirical_eval _ _ _ f.continuous
  refine ⟨fun x => (uniform (Fin n)).expect fun i => c i (x i),?_,fun Q => ?_⟩
  · dsimp only
    rw [h,swap_expect]
    refine expect_congr _ fun i => ?_
    rw [← he,msg_sum]
    rfl
  · dsimp only
    rw [h,swap_expect]
    refine expect_mono _ fun i => ?_
    refine le_trans (le_of_eq ?_) (hc i _)
    rw [msg_sum]
    rfl

end bent

section graph
variable {L : Type*} [Fintype L] {n : ℕ} {s t b : ℝ}

/-- Fewer edges are the same edges seen through noise, the same for all models. -/
theorem thinned (M N : SBM L) (hs : 0 ≤ s) (hst : s ≤ t) (sm : Small (t/n) b)
    (hm : ∀ a c, M.kernel a c ≤ b) (hw : ∀ a c, N.kernel a c ≤ b) :
    Through (M.channel (n := n) t) (N.channel t) (M.channel s) (N.channel s) := by
  have hn : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := sm.pos
      rw [h] at this
      simp at this
    · exact Nat.cast_pos.mpr h
  have ht : 0 < t := by
    have := mul_pos sm.pos hn
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have hr : s/t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hs ht.le,(div_le_one ht).mpr hst⟩
  have h (N : SBM L) (hw : ∀ a c, N.kernel a c ≤ b) (x : Labels n L) : N.channel (n := n) s x =
      (N.channel t x).output fun g => push (mask (s/t) (Edge n)) (keep g) := by
    have hv (e : Edge n) : N.rate t x e ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (mul_nonneg ht.le (N.positive _ _).le) hn.le,?_⟩
      have h₁ : N.rate t x e = t/n*N.kernel (x e.val.1) (x e.val.2) := by
        unfold Model.rate
        ring
      rw [h₁]
      have h₂ := mul_le_mul_of_nonneg_left (hw (x e.val.1) (x e.val.2)) sm.pos.le
      have h₃ := sm.sparse
      linarith
    have he : (fun e => s/t*N.rate t x e) = N.rate s x := by
      funext e
      unfold Model.rate
      field_simp
    classical
    apply weights_ext
    intro g
    have h₁ := mask_mean hr hv fun m => if m = g then 1 else 0
    rw [he] at h₁
    have h₂ : (toss (N.rate s x)).expect (fun m => if m = g then 1 else 0) =
        (N.channel s x).weight g := by
      change (N.channel s x).expect _ = _
      simp [expect]
    rw [h₂] at h₁
    rw [← h₁]
    refine expect_congr _ fun m => ?_
    change _ = (push (mask (s/t) (Edge n)) (keep m)).weight g
    unfold push
    refine expect_congr _ fun m' => ?_
    congr
  exact ⟨_,h M hm,h N hw⟩

end graph
end Twin
end Visibility

module
public import Visibility.GroupsPaid
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! All observations at one point of the path, as one channel at every vertex,
and its comparison with a fixed richer channel. -/

set_option linter.unusedSectionVars false

namespace Twin
variable {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y']

theorem iso_twin {W : Side X Y} {V : Side X Y'} (h : W.Iso V) (F : Pair X) :
    twin W.kernel W.kernel F = twin V.kernel V.kernel F :=
  twin_reindex h.e h.channel h.channel F

end Twin

namespace Route
open MarkFlow Marks Twin Split Astra.Binary
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
variable {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem coin_total_pos {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < (coin q).weight b := by
  have h := clip_eq hq.1.le hq.2.le
  cases b <;> simp only [coin,h,Bool.false_eq_true,↓reduceIte] <;> linarith [hq.1,hq.2]

theorem coin_on {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) : (coin q).weight true = q := by
  simp only [coin,clip_eq hq.1.le hq.2.le,↓reduceIte]

theorem coin_off {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) : (coin q).weight false = 1-q := by
  simp only [coin,clip_eq hq.1.le hq.2.le,Bool.false_eq_true,↓reduceIte]

/-- The channel is used with probability `q`, and the switch is seen. Otherwise
noise is shown. -/
def switched (R : Side L Y) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) : Side L (Bool × Y) where
  kernel a := (coin q).bind fun b => if b then R.kernel a else R.base
  base := (coin q).bind fun _ => R.base
  positive a y := mul_pos (coin_total_pos hq _) (by
    obtain ⟨b,y⟩ := y
    cases b
    · simpa using R.full y
    · simpa using R.positive a y)
  full y := mul_pos (coin_total_pos hq _) (R.full _)

/-- One switch at every vertex. -/
theorem switched_twin (R : Side L Y) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) {n : ℕ}
    (F : Pair (Labels n L)) :
    twin ((switched R hq).column n).kernel ((switched R hq).column n).kernel F =
      averaged (fun j : Fin n => R.atLabel j) (fun _ => q) F := by
  rw [← mixed_twin (fun j : Fin n => R.atLabel j) (p := fun _ => q) fun _ => hq]
  have h (x : Labels n L) (y : Fin n → Bool × Y) :
      (((switched R hq).column n).kernel x).weight y =
        ((mixed (fun j : Fin n => R.atLabel j) (p := fun _ => q) fun _ => hq).kernel x).weight
          ((Side.zipEquiv n Bool Y).symm y) := by
    change ∏ j, (coin q).weight (y j).1*(if (y j).1 then R.kernel (x j) else R.base).weight (y j).2 =
      (∏ j, (coin (1*q)).weight (y j).1)*
        ∏ j, (if (y j).1 then R.kernel (x j) else R.base).weight (y j).2
    rw [Finset.prod_mul_distrib,one_mul]
  exact twin_reindex (Side.zipEquiv n Bool Y).symm h h F

/-- One slot at every vertex needs no second index. -/
theorem marks_one (R : Side L Y) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) {n : ℕ}
    (F : Pair (Labels n L)) :
    averaged (marks R 1) (fun _ => q) F =
      averaged (fun j : Fin n => R.atLabel j) (fun _ => q) F := by
  rw [← mixed_twin (fun j : Fin n => R.atLabel j) (p := fun _ => q) fun _ => hq,
    ← mixed_twin (marks R 1) (p := fun _ => q) fun _ => hq]
  let e : Fin n × Fin 1 ≃ Fin n := Equiv.prodUnique _ _
  let E : Obs (Fin n × Fin 1) × (Fin n × Fin 1 → Y) ≃ Obs (Fin n) × (Fin n → Y) :=
    (e.arrowCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _))
  have h (x : Labels n L) (y : Obs (Fin n × Fin 1) × (Fin n × Fin 1 → Y)) :
      ((mixed (marks R 1) (p := fun _ => q) fun _ => hq).kernel x).weight y =
        ((mixed (fun j : Fin n => R.atLabel j) (p := fun _ => q) fun _ => hq).kernel x).weight
          (E y) := by
    change (∏ s, (coin (1*q)).weight (y.1 s))*(∏ s : Fin n × Fin 1,
        (if y.1 s then R.kernel (x s.1) else R.base).weight (y.2 s)) =
      (∏ j, (coin (1*q)).weight (y.1 (j,0)))*
        ∏ j, (if y.1 (j,0) then R.kernel (x j) else R.base).weight (y.2 (j,0))
    rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
    simp
  exact twin_reindex E h h F

section single

/-- A layer shows more than switches that are on less often. -/
theorem switched_single (V : Side L Y) {r z : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (h : r ≤ z) :
    Single (gate V hz).kernel (switched V hr).kernel := by
  classical
  have hq : r/z ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hr.1.le hz.1.le,(div_le_one hz.1).mpr h⟩
  have c₁ : (coin (r/z)).weight true = r/z := by
    simp only [coin,clip_eq hq.1 hq.2,↓reduceIte]
  have c₂ : (coin (r/z)).weight false = 1-r/z := by
    simp only [coin,clip_eq hq.1 hq.2,Bool.false_eq_true,↓reduceIte]
  let N : Y ⊕ Unit → FiniteLaw (Bool × Y) := Sum.elim
    (fun y => (coin (r/z)).bind fun b => if b then point y else V.base)
    (fun _ => (point false).bind fun _ => V.base)
  refine ⟨N,fun a => ?_⟩
  apply weights_ext
  rintro ⟨b,y⟩
  change (coin r).weight b*(if b then V.kernel a else V.base).weight y =
    (gatedLaw hz (V.kernel a)).expect fun o => (N o).weight (b,y)
  rw [gate_expect]
  change _ = z*(V.kernel a).expect (fun o => (coin (r/z)).weight b*
    (if b then point o else V.base).weight y)+(1-z)*((point false).weight b*V.base.weight y)
  rw [expect_mul_left]
  have hz' := hz.1.ne'
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,coin_off hr,c₂,expect_const,point]
    field_simp
    ring
  · have e : (V.kernel a).expect (fun o => if y = o then 1 else 0) = (V.kernel a).weight y := by
      simp [expect]
    simp only [↓reduceIte,coin_on hr,c₁,point,Bool.true_eq_false,e]
    field_simp
    ring

theorem switched_full (V : Side L Y) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    Single V.kernel (switched V hq).kernel := by
  classical
  refine ⟨fun y => (coin q).bind fun b => if b then point y else V.base,fun a => ?_⟩
  apply weights_ext
  rintro ⟨b,y⟩
  change (coin q).weight b*(if b then V.kernel a else V.base).weight y =
    (V.kernel a).expect fun o => (coin q).weight b*(if b then point o else V.base).weight y
  rw [expect_mul_left]
  congr 1
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,expect_const]
  · have e : (V.kernel a).expect (fun o => (point o).weight y) = (V.kernel a).weight y := by
      change (V.kernel a).expect (fun o => if y = o then 1 else 0) = _
      simp [expect]
    simp only [↓reduceIte,e]

end single

theorem coarser_refl (A : Messages L) : Coarser A A := by
  classical
  refine ⟨id,fun i l => ?_⟩
  simp

theorem coarser_trans {A B D : Messages L} (h : Coarser A B) (h' : Coarser B D) : Coarser A D := by
  classical
  obtain ⟨g,hg⟩ := h
  obtain ⟨k,hk⟩ := h'
  refine ⟨fun z => g (k z),fun i l => ?_⟩
  have h₁ (z : D.Z) : D.ν.weight z*(D.w z).val l*(if g (k z) = i then (1:ℝ) else 0) =
      ∑ y, (D.ν.weight z*(D.w z).val l*(if k z = y then 1 else 0))*(if g y = i then 1 else 0) := by
    rw [Finset.sum_eq_single (k z) (fun y _ hy => by rw [ite_eq_right hy.symm]; ring)
      (fun hy => (hy (Finset.mem_univ _)).elim),ite_eq_left rfl,mul_one]
  calc
    _ = ∑ z, D.ν.weight z*(D.w z).val l*(if g (k z) = i then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      congr
    _ = ∑ y, (∑ z, D.ν.weight z*(D.w z).val l*(if k z = y then (1:ℝ) else 0))*
        (if g y = i then 1 else 0) := by
      simp only [h₁,Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ y, (B.ν.weight y*(B.w y).val l)*(if g y = i then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hk y l]
    _ = _ := by
      rw [← hg i l]

variable (M : SBM L) (π : Grouping L C) (S : Sizes) {μ q r : ℝ} (hμ : 0 < μ) (A : Messages L)
  (m : ℕ) (hq : q ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1)

/-- All observations of one vertex except the last thin layer. -/
def before := (switched (slot M hμ A) hq).append (bundle M π S hμ A m)

/-- All observations of one vertex at one point of the path. -/
def step := (before M π S hμ A m hq).append (switched (Side.classNoise π) hr)

/-- A richer channel that serves a whole step of the path. -/
def upper := (bare M S hμ A m).append
  ((gate (Side.classNoise π) S.hz).append (gate (Side.classNoise π) S.hz))

/-- One slot can be seen before everything else. -/
theorem slot_first : Single (bundle M π S hμ A (m+1)).kernel
    ((slot M hμ A).append (bundle M π S hμ A m)).kernel := by
  let V := slot M hμ A
  let T := Side.tensor fun _ : Fin m => slot M hμ A
  let H := store M S A
  let G := gate (Side.classNoise π) S.hz
  have h₁ : Single (bundle M π S hμ A (m+1)).kernel ((H.append (V.append T)).append G).kernel :=
    append_single (append_single (single_refl _)
      (iso_single (Side.split_tensor fun _ : Fin (m+1) => slot M hμ A).symm)) (single_refl _)
  have h₂ : ((H.append (V.append T)).append G).Iso (V.append ((H.append T).append G)) :=
    { e := { toFun := fun p => (p.1.2.1,((p.1.1,p.1.2.2),p.2))
             invFun := fun p => ((p.2.1.1,(p.1,p.2.1.2)),p.2.2)
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
      channel := fun x p => by
        change (H.kernel x).weight p.1.1*((V.kernel x).weight p.1.2.1*(T.kernel x).weight p.1.2.2)*
          (G.kernel x).weight p.2 = (V.kernel x).weight p.1.2.1*((H.kernel x).weight p.1.1*
            (T.kernel x).weight p.1.2.2*(G.kernel x).weight p.2)
        ring
      base := fun p => by
        change H.base.weight p.1.1*(V.base.weight p.1.2.1*T.base.weight p.1.2.2)*G.base.weight p.2 =
          V.base.weight p.1.2.1*(H.base.weight p.1.1*T.base.weight p.1.2.2*G.base.weight p.2)
        ring }
  exact single_trans h₁ (iso_single h₂)

variable {M π S A m}

theorem before_bundle {B : Messages L} {k : ℕ} (h : Coarser A B) (hm : m+1 ≤ k) :
    Single (bundle M π S hμ B k).kernel (before M π S hμ A m hq).kernel :=
  single_trans (bundle_fewer M S hμ h hm) (single_trans (slot_first M π S hμ A m)
    (append_single (switched_full _ hq) (single_refl _)))

theorem step_upper {B : Messages L} {k : ℕ} (h : Coarser A B) (hm : m+1 ≤ k) (hz : r ≤ S.z) :
    Single (upper M π S hμ B k).kernel (step M π S hμ A m hq hr).kernel :=
  single_trans (iso_single (Side.Iso.assoc (bare M S hμ B k) (gate (Side.classNoise π) S.hz)
    (gate (Side.classNoise π) S.hz)).symm)
      (append_single (before_bundle hμ hq h hm) (switched_single _ hr S.hz hz))

variable (M π S A m)

section joint
variable {n : ℕ} {Y₀ : Type*} [Fintype Y₀] (G G' : Side (Labels n L) Y₀)

/-- The data of all vertices before the last layer, and the graph. -/
def early := ((before M π S hμ A m hq).column n).append G

/-- The last layer. -/
def last (n : ℕ) : Side (Labels n L) (Fin n → Bool × C) :=
  (switched (Side.classNoise π) hr).column n

theorem last_twin (F : Pair (Labels n L)) :
    twin (last π hr n).kernel (last π hr n).kernel F = thin π r F :=
  switched_twin _ hr F

theorem before_twin (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    twin ((before M π S hμ A m hq).column n).kernel ((before M π S hμ A m hq).column n).kernel F P Q =
      averaged (marks (slot M hμ A) 1) (fun _ => q)
        (twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel F)
          P Q := by
  rw [marks_one _ hq,← switched_twin _ hq]
  have h := iso_twin (Side.column_append (switched (slot M hμ A) hq) (bundle M π S hμ A m) n) F
  exact (congrFun (congrFun h.symm P) Q).trans (twin_append _ _ _ _ P Q F)

/-- The staged mean over one thickness of the layer, as a mean over the data of one experiment. -/
theorem early_twin (F : Pair (Labels n L)) (P Q : FiniteLaw (Labels n L)) :
    twin (early M π S hμ A m hq G).kernel (early M π S hμ A m hq G').kernel F P Q =
      averaged (marks (slot M hμ A) 1) (fun _ => q)
        (twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
          (twin G.kernel G'.kernel F)) P Q := by
  unfold early
  rw [twin_append]
  exact before_twin M π S hμ A m hq _ P Q

/-- The relative entropy of all data at one thickness. -/
theorem early_cost (P : FiniteLaw (Labels n L)) :
    cost ((early M π S hμ A m hq G).append (last π hr n)).kernel
      ((early M π S hμ A m hq G').append (last π hr n)).kernel P P =
      averaged (marks (slot M hμ A) 1) (fun _ => q)
        (twin ((bundle M π S hμ A m).column n).kernel ((bundle M π S hμ A m).column n).kernel
          (thin π r (cost G.kernel G'.kernel))) P P := by
  rw [cost_append,cost_exchange,cost_self,zero_add,← before_twin M π S hμ A m hq,
    ← last_twin π hr]
  have h (P : FiniteLaw (Labels n L)) : cost (early M π S hμ A m hq G).kernel
      (early M π S hμ A m hq G').kernel P P =
      twin ((before M π S hμ A m hq).column n).kernel ((before M π S hμ A m hq).column n).kernel
        (cost G.kernel G'.kernel) P P := by
    unfold early
    rw [cost_append,cost_self,zero_add]
  rw [twin_diag _ h P]
  exact twin_comm _ _ _ _ _ _ _

end joint

end Route
end Visibility

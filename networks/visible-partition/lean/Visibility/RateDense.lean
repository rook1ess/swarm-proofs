module
public import Visibility.RateEdges

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Marks of the classes and marks of the labels at two densities. The mean over
the density of the class marks is again a mean of functionals of the posterior.
-/
namespace Inside
open MeasureTheory SBM Pin MarkFlow Twin Astra.Binary
universe u v

section sifts
variable {X : Type*} [Fintype X] {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S']
  [DecidableEq S'] {Z : S → Type*} [∀ s, Fintype (Z s)] {Z' : S' → Type*} [∀ s, Fintype (Z' s)]
  (H : ∀ s, Side X (Z s)) (G : ∀ s, Side X (Z' s))

theorem condition_mean {Y I : Type*} [Fintype Y] [Fintype I] (K : X → FiniteLaw Y)
    (p : FiniteLaw I) (F : I → Eval X) (P : FiniteLaw X) :
    condition K (fun Q => p.expect fun i => F i Q) P = p.expect fun i => condition K (F i) P :=
  swap_expect _ _ _

theorem sift_comm (p q : ℝ) (F : Eval X) : sift H p (sift G q F) = sift G q (sift H p F) := by
  funext P
  unfold sift
  simp only [condition_mean]
  rw [swap_expect]
  exact expect_congr _ fun B => expect_congr _ fun B' => condition_comm _ _ _ _

theorem sift_smooth {T : Eval X → ℝ} (hT : Mean T) (Φ : Eval X) {p : ℝ}
    (hp : p ∈ Set.Ioo (0:ℝ) 1) : ∃ D, HasDerivAt (fun q => T (sift H q Φ)) D p := by
  let f := fun B : Obs S => T (condition (shown H B).kernel Φ)
  have hd := coins_deriv (p := fun (r : ℝ) (_ : S) => r) (v := fun _ => 1) (f := fun _ => f)
    (f' := fun _ => 0) (s := p) (fun _ => hp) (fun _ => hasDerivAt_id p)
    (fun B => hasDerivAt_const p (f B))
  have he (q : ℝ) : T (sift H q Φ) = (coins fun _ : S => q).expect f := hT.expect _ _
  simp only [he]
  exact ⟨_,hd⟩

end sifts

variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  [Nonempty C] {M : SBM L} {π : Grouping L C} {n : ℕ} {Y : Type v} [Fintype Y]

def classMarks (π : Grouping L C) (n : ℕ) : Fin n → Side (Labels n L) C :=
  fun j => (Side.classNoise π).atLabel j

def labelMarks (L : Type u) [Fintype L] [DecidableEq L] [Nonempty L] (n : ℕ) :
    Fin n → Side (Labels n L) L := fun j => (noisy : Side L L).atLabel j

/-- The mean with the classes marked at density `ζ` and the labels at density `δ`. -/
theorem dual_full (W : Side L Y) (t : ℝ) {ζ δ : ℝ} (hζ : ζ ∈ Set.Ioo (0:ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (F : Eval (Labels n L)) :
    ((W.append (gate (Side.classNoise π) hζ)).append (gate noisy hδ)).fullEval M t F =
      W.fullEval M t (sift (classMarks π n) ζ (sift (labelMarks L n) δ F)) := by
  rw [full_gate,full_gate]
  rfl

/-- The integral over the density of the class marks. -/
def across (W : Side L Y) (M : SBM L) (π : Grouping L C) (t a b : ℝ) (F : Eval (Labels n L)) : ℝ :=
  ∫ ζ in a..b, W.fullEval M t (sift (classMarks π n) ζ F)

omit [DecidableEq L] [Nonempty L] in
theorem across_cont (W : Side L Y) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (F : Eval (Labels n L)) :
    ContinuousOn (fun ζ => W.fullEval M t (sift (classMarks π n) ζ F)) (Set.Icc a b) := by
  intro ζ hζ
  obtain ⟨D,hD⟩ := sift_smooth (classMarks π n) (full_meanfn W M t) F
    (p := ζ) ⟨ha.trans_le hζ.1,hζ.2.trans_lt hb⟩
  exact hD.continuousAt.continuousWithinAt

omit [DecidableEq L] [Nonempty L] in
theorem across_int (W : Side L Y) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (F : Eval (Labels n L)) : IntervalIntegrable
      (fun ζ => W.fullEval M t (sift (classMarks π n) ζ F)) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact across_cont W t ha hb F)

omit [DecidableEq L] [Nonempty L] in
theorem across_mean (W : Side L Y) (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Mean (across (n := n) W M π t a b) where
  mono {F G} h := intervalIntegral.integral_mono_on hab (across_int W t ha hab hb F)
    (across_int W t ha hab hb G) fun ζ _ => (mean_sift (classMarks π n) (full_meanfn W M t) ζ).mono h
  add F G := by
    unfold across
    rw [← intervalIntegral.integral_add (across_int W t ha hab hb F) (across_int W t ha hab hb G)]
    congr 1
    funext ζ
    exact (mean_sift (classMarks π n) (full_meanfn W M t) ζ).add F G
  mul r F := by
    unfold across
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext ζ
    exact (mean_sift (classMarks π n) (full_meanfn W M t) ζ).mul r F

/-- The gain constant of noisy copies. -/
def gain (O : Type u) [Fintype O] : ℝ := scale O/2/(1+16)

theorem gain_pos (O : Type u) [Fintype O] [Nonempty O] : 0 < gain O := by
  have := scale_pos (L := O)
  unfold gain
  positivity

/-- The class marks can add only a bounded amount per vertex. -/
theorem class_total (W : Side L Y) (t : ℝ) {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    gain C*across (n := n) W M π t a b (sift (labelMarks L n) δ (classCovs π)) ≤ n := by
  let T := fun F : Eval (Labels n L) => W.fullEval M t (sift (labelMarks L n) δ F)
  have hT : Mean T := mean_sift (labelMarks L n) (full_meanfn W M t) δ
  let Φ := energyOf (labelFn (n := n) (L := L))
  have hs := (scale_pos (L := C)).le
  have h₁ (ζ : ℝ) (hζ : ζ ∈ Set.Ioo (0:ℝ) 1) :
      ∃ D, HasDerivAt (fun q => T (sift (classMarks π n) q Φ)) D ζ ∧
        gain C*T (sift (classMarks π n) ζ (classCovs π)) ≤ D :=
    sift_growth (classMarks π n) hT (Φ := Φ) (Λ := fun j => spreadsOf (classOf π j) labelFn)
      (κ := scale C/2) (c := 16) (by positivity) (by norm_num)
      (fun j P => spreadsOf_nonneg _ _ P) (fun j P => energy_gain (classOf π j) labelFn P)
      (fun j P => spreads_keep (classOf π j) labelFn P) hζ
  choose! g' hg using h₁
  have hin (x : ℝ) (hx : x ∈ Set.Icc a b) : x ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have h₂ (ζ : ℝ) (F : Eval (Labels n L)) : T (sift (classMarks π n) ζ F) =
      W.fullEval M t (sift (classMarks π n) ζ (sift (labelMarks L n) δ F)) := by
    unfold T
    rw [sift_comm]
  have h₃ := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun q => T (sift (classMarks π n) q Φ)) (g' := g')
    (φ := fun ζ => gain C*T (sift (classMarks π n) ζ (classCovs π))) hab
    (fun x hx => (hg x (hin x hx)).1.continuousAt.continuousWithinAt)
    (fun x hx => (hg x (hin x (Set.Ioo_subset_Icc_self hx))).1.hasDerivWithinAt) (by
      simp only [h₂]
      exact (continuousOn_const.mul (across_cont W t ha hb _)).integrableOn_Icc)
    fun x hx => (hg x (hin x (Set.Ioo_subset_Icc_self hx))).2
  rw [intervalIntegral.integral_const_mul] at h₃
  simp only [h₂] at h₃
  have h₄ (ζ : ℝ) : T (sift (classMarks π n) ζ Φ) ∈ Set.Icc (0:ℝ) n := by
    have hm := mean_sift (classMarks π n) hT ζ
    constructor
    · exact hm.nonneg fun P => (label_energy P).1
    · have h := hm.mono (F := Φ) (G := fun _ => (n:ℝ)) fun P => (label_energy P).2
      apply h.trans_eq
      have h₅ : W.fullEval M (n := n) t (fun _ => (n:ℝ)) = n := W.full_const M t _
      have h₆ {S : Type} [Fintype S] [DecidableEq S] (H : S → Side (Labels n L) C) (q r : ℝ) :
          sift H q (fun _ => r) = fun _ => r := by
        funext P
        unfold sift condition
        simp only [expect_const]
      have h₇ (q r : ℝ) : sift (labelMarks L n) q (fun _ => r) = fun _ => r := by
        funext P
        unfold sift condition
        simp only [expect_const]
      unfold T
      rw [h₆,h₇,h₅]
  have h₅ := (h₄ a).1
  have h₆ := (h₄ b).2
  simp only [h₂] at h₅ h₆
  unfold across
  linarith

/-- The hidden energy grows with the density of the label marks. -/
theorem label_growth (W : Side L Y) (t : ℝ) {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hδ : δ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ D, HasDerivAt (fun q => across (n := n) W M π t a b
      (sift (labelMarks L n) q (energyOf (hiddenFn M π)))) D δ ∧
      gain L*across (n := n) W M π t a b (sift (labelMarks L n) δ (labelCovs M π)) ≤ D := by
  have hs := (scale_pos (L := L)).le
  exact sift_growth (labelMarks L n) (across_mean W t ha hab hb) (Φ := energyOf (hiddenFn M π))
    (Λ := fun j => spreadsOf (labelsAt n j) (hiddenFn M π)) (κ := scale L/2) (c := 16)
    (by positivity) (by norm_num) (fun j P => spreadsOf_nonneg _ _ P)
    (fun j P => energy_gain (labelsAt n j) (hiddenFn M π) P)
    (fun j P => spreads_keep (labelsAt n j) (hiddenFn M π) P) hδ

theorem label_monotone (W : Side L Y) (t : ℝ) {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hq : q ∈ Set.Ioo (0:ℝ) 1) (hpq : p ≤ q) :
    across (n := n) W M π t a b (sift (labelMarks L n) p (energyOf (hiddenFn M π))) ≤
      across (n := n) W M π t a b (sift (labelMarks L n) q (energyOf (hiddenFn M π))) :=
  sift_monotone (labelMarks L n) (across_mean W t ha hab hb) (fun _ P => energy_grows _ _ P) hp hq hpq

end Inside
end Visibility

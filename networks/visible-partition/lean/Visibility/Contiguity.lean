module
public import Visibility.Model

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- A sequence of graph laws uses all labelled simple graphs on Fin n. -/
abbrev GraphLaw := ∀ n : ℕ, FiniteLaw (Graph n)
abbrev Test := ∀ n : ℕ, Graph n → Prop

def observe {L : Type*} [Fintype L] (M : SBM L) (t : ℝ) : GraphLaw := fun n => M.law n t

def Contiguous (P Q : GraphLaw) : Prop := ∀ A : Test, Vanishes P A → Vanishes Q A
def Mutual (P Q : GraphLaw) : Prop := ∀ A : Test, Vanishes P A ↔ Vanishes Q A

variable {P Q R : GraphLaw}

theorem Mutual.trans (h : Mutual P Q) (h' : Mutual Q R) : Mutual P R :=
  fun A => (h A).trans (h' A)

theorem Mutual.symm (h : Mutual P Q) : Mutual Q P := fun A => (h A).symm

theorem Mutual.forward (h : Mutual P Q) : Contiguous P Q := fun A => (h A).mp

theorem contiguous_of_control {B : ℝ} (h : ∀ᶠ n in atTop, Controls (P n) (Q n) B) :
    Contiguous P Q := by
  intro A ha
  unfold Vanishes at *
  have hh := (ha.const_mul B).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => prob_nonneg _ _)
  filter_upwards [h] with n hn
  have he := hn _ (hit_mem (A n))
  exact (Real.le_sqrt (prob_nonneg _ _) ((sq_nonneg _).trans he)).mpr he

theorem mutual_of_control {B : ℝ} (h : ∀ᶠ n in atTop,
    Controls (P n) (Q n) B ∧ Controls (Q n) (P n) B) : Mutual P Q :=
  fun A => ⟨contiguous_of_control (h.mono fun _ h => h.1) A,
    contiguous_of_control (h.mono fun _ h => h.2) A⟩

theorem vanish_union {A D : Test} (ha : Vanishes P A) (hd : Vanishes P D) :
    Vanishes P (fun n g => A n g ∨ D n g) := by
  unfold Vanishes at *
  have hh := ha.add hd
  rw [zero_add] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => prob_nonneg _ _)
    (Eventually.of_forall fun _ => prob_union _ _ _)

theorem small_not_all {A : Test} (ha : Vanishes P A) :
    ∃ n g, ¬ A n g := by
  by_contra! h
  obtain ⟨n,hn⟩ := (Tendsto.eventually_lt_const zero_lt_one ha).exists
  have he : hit (A n) = fun _ => 1 := funext fun g => by simp [hit,h]
  simp [prob,he] at hn

/-- No tests can distinguish these candidates with both errors vanishing. -/
theorem Contiguous.no_test (h : Contiguous P Q) (A : Test)
    (ha : Vanishes P A) : ¬ Vanishes Q (fun n g => ¬ A n g) := by
  intro hd
  obtain ⟨n,g,hg⟩ := small_not_all (vanish_union (h _ ha) hd)
  exact hg (Classical.em _)

abbrev Statistic (Y : Type*) := ∀ n : ℕ, Graph n → Y

variable {Y : Type*} [MetricSpace Y] {T : Statistic Y} {x y : Y}

def Consistent (P : GraphLaw) (T : Statistic Y) (x : Y) :=
  ∀ ε : ℝ, 0 < ε → Vanishes P (fun n g => ε < dist (T n g) x)

theorem Contiguous.transfer (h : Contiguous P Q) (hc : Consistent P T x) :
    Consistent Q T x := fun ε hε => h _ (hc ε hε)

theorem Consistent.unique (hx : Consistent P T x) (hy : Consistent P T y) : x = y := by
  by_contra h
  have hd := dist_pos.mpr h
  have he : 0 < dist x y / 3 := by positivity
  obtain ⟨n,g,hg⟩ := small_not_all (vanish_union (hx _ he) (hy _ he))
  push Not at hg
  have ht := dist_triangle x (T n g) y
  rw [dist_comm x (T n g)] at ht
  linarith [hg.1,hg.2]

theorem Contiguous.identifies (h : Contiguous P Q) (hx : Consistent P T x)
    (hy : Consistent Q T y) : x = y := (h.transfer hx).unique hy

universe u

/-- All-model consistency has a single graph-only statistic outside the
quantifiers over models and densities. -/
def Estimable (F : ∀ (L : Type u) [Fintype L], SBM L → ℝ → Y) :=
  ∃ T : Statistic Y, ∀ (L : Type u) [Fintype L] (M : SBM L) (t : ℝ), 0 < t →
    Consistent (observe M t) T (F L M t)

theorem Estimable.same {L K : Type u} [Fintype L] [Fintype K] {M : SBM L} {D : SBM K}
    {t s : ℝ} {F : ∀ (A : Type u) [Fintype A], SBM A → ℝ → Y}
    (h : Estimable F) (ht : 0 < t) (hs : 0 < s)
    (hc : Contiguous (observe M t) (observe D s)) : F L M t = F K D s := by
  obtain ⟨T,hT⟩ := h
  exact hc.identifies (hT _ M _ ht) (hT _ D _ hs)

end Visibility

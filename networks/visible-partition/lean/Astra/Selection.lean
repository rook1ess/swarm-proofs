module

public import Astra.Optimum

@[expose] public section
noncomputable section
namespace Astra.Engine
open Chain Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {S : Sym L}
  {t u : ℝ} (E : Engine S t) (D : Engine S u)

def Before := ∀ x : Balanced L, Refines (E.T x).val (D.T x).val

def extremity (w : ℕ) := (end_fixed S E w (full_allowed S E)).choose

theorem ext_limit (w : ℕ) :
    Tendsto (profile S E w (full L)) atTop (𝓝 (E.extremity w)) :=
  (end_fixed S E w (full_allowed S E)).choose_spec.1

theorem ext_fixed (w : ℕ) : E.T (E.extremity w) = E.extremity w :=
  (end_fixed S E w (full_allowed S E)).choose_spec.2

theorem ext_mono (h : E.Before D) (w : ℕ) :
    Refines (E.extremity w).val (D.extremity w).val := by
  have hp : Chain.Le (profile S E w (full L)) (profile S D w (full L)) := by
    apply profile_least
    have hh : Chain.Le (advance S E w (full L) (profile S D w (full L)))
        (advance S D w (full L) (profile S D w (full L))) := by
      intro i
      unfold advance
      split
      · exact Refines.refl _
      · exact h _
    rw [stationary] at hh
    exact hh
  exact Refines.limit (E.ext_limit w) (D.ext_limit w) (Eventually.of_forall hp)

theorem ext_near {b : Balanced L} (hb : E.T b = b) (w : ℕ) :
    E.potential b - E.potential (E.extremity w) ≤ t/2 * (cc S (full L) (full L)/spanSize w) := by
  have h : Allowed S E b := by unfold Allowed; rw [hb]; exact Refines.refl _
  obtain ⟨z,hz,_⟩ := end_fixed S E w h
  have hm := far_mono S E w (b := b) (c := full L) (refines_reveal b.property) hz (E.ext_limit w)
  exact (sub_le_sub_left hm _).trans (translate S E w h hz)

/-- The same filter is used simultaneously for all site experiments. -/
def widths := Ultrafilter.of (atTop : Filter ℕ)

def select := (widths.map E.extremity).lim

theorem select_limit : Tendsto E.extremity (widths : Filter ℕ) (𝓝 E.select) :=
  (widths.map E.extremity).le_nhds_lim

theorem select_fixed : E.T E.select = E.select := by
  have he : E.T ∘ E.extremity = E.extremity := funext E.ext_fixed
  have h := E.T_cont.continuousAt.tendsto.comp E.select_limit
  rw [he] at h
  exact tendsto_nhds_unique h E.select_limit

theorem select_mono (h : E.Before D) : Refines E.select.val D.select.val :=
  Refines.limit E.select_limit D.select_limit (Eventually.of_forall (E.ext_mono D h))

def value := E.potential E.select

theorem best {b : Balanced L} (hb : E.T b = b) : E.potential b ≤ E.value := by
  have hs : Tendsto spanSize (widths : Filter ℕ) atTop := by
    apply Tendsto.mono_left _ (show (widths : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    have h : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_atTop_add_const_right _ _ (h.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have he := (hs.const_div_atTop (cc S (full L) (full L))).const_mul (t/2)
  rw [mul_zero] at he
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (E.potential_cont.continuousAt.tendsto.comp E.select_limit)) he
    (Eventually.of_forall (E.ext_near hb)))

omit [DecidableEq L] [Nonempty L] in
theorem ascent (x : Balanced L)
    (ho : Refines x.val (E.T x).val ∨ Refines (E.T x).val x.val) :
    E.potential x ≤ E.potential (E.T x) := by
  have hh := E.support x (E.T x) ho
  have he := S.ordered_square ho
  rw [S.coupling_comm x.val] at he
  unfold potential
  linarith [mul_le_mul_of_nonneg_left he E.nonneg]

theorem ordered_best (x : Balanced L)
    (ho : Refines x.val (E.T x).val ∨ Refines (E.T x).val x.val) :
    E.potential x ≤ E.value := by
  let a := fun k : ℕ => E.T^[k] x
  have hs (k : ℕ) : a (k+1) = E.T (a k) := Function.iterate_succ_apply' _ _ _
  have h₁ (i j : ℕ) (h : i ≤ j) (h₀ : Refines x.val (E.T x).val) :
      Refines (a i).val (a j).val := by
    induction j,h using Nat.le_induction with
    | base => exact Refines.refl _
    | succ j _ ih =>
      apply ih.trans
      clear ih
      have hw (k : ℕ) : Refines (a k).val (a (k+1)).val := by
        induction k with
        | zero => exact h₀
        | succ k ih => rw [hs (k+1),hs k]; rw [hs k] at ih; exact E.mono ih
      exact hw _
  have h₂ (i j : ℕ) (h : i ≤ j) (h₀ : Refines (E.T x).val x.val) :
      Refines (a j).val (a i).val := by
    have hw (k : ℕ) : Refines (a (k+1)).val (a k).val := by
      induction k with
      | zero => exact h₀
      | succ k ih => rw [hs (k+1),hs k]; rw [hs k] at ih; exact E.mono ih
    induction j,h using Nat.le_induction with
    | base => exact Refines.refl _
    | succ j _ ih => exact (hw j).trans ih
  obtain ⟨y,hy⟩ := chain_converges a (ho.imp
    (fun h i j hij => h₁ i j hij h) (fun h i j hij => h₂ i j hij h))
  have he : E.T y = y := by
    have hu := hy.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,hs] at hu
    exact tendsto_nhds_unique (E.T_cont.continuousAt.tendsto.comp hy) hu
  have hm : Monotone (fun k => E.potential (a k)) := by
    apply monotone_nat_of_le_succ
    intro k
    have hh := ho.imp (h₁ k (k+1) (by omega)) (h₂ k (k+1) (by omega))
    rw [hs] at hh ⊢
    exact E.ascent _ hh
  exact le_trans (ge_of_tendsto (E.potential_cont.continuousAt.tendsto.comp hy)
    (Eventually.of_forall fun k => hm (Nat.zero_le k))) (E.best he)

end Astra.Engine

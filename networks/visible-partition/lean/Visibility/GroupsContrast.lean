module
public import Visibility.GroupsSpread
public import Visibility.GroupsCollect

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Products of the fields of several marks separate the classes. Mean squares of
such contrasts for fine marks dominate those for coarser marks. -/

set_option linter.unusedSectionVars false

namespace Marks
open Real Split
variable {C Z I : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z] [Fintype I]
  (N : SBM C) {d b τ : ℝ}

/-- A signed combination of the likelihoods of a list of marks. -/
def contrast (w : Z → Msg C) (η : C → ℝ) (k : ℕ) (z : Fin k → Z) : ℝ :=
  ∑ c, η c*∏ i, N.field c (w (z i))

/-- The mean square of a contrast over independent marks. -/
def energy (ν : FiniteLaw Z) (w : Z → Msg C) (η : C → ℝ) (k : ℕ) : ℝ :=
  (FiniteLaw.pi fun _ : Fin k => ν).expect fun z => contrast N w η k z^2

variable {N} {ν : FiniteLaw Z} {w : Z → Msg C} {μ : FiniteLaw I} {w' : I → Msg C}

theorem contrast_cons (η : C → ℝ) (k : ℕ) (y : Z) (z : Fin k → Z) :
    contrast N w η (k+1) (Fin.cons (α := fun _ => Z) y z) =
      contrast N w (fun c => η c*N.field c (w y)) k z := by
  unfold contrast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

theorem contrast_sub (η ζ : C → ℝ) (r : ℝ) (k : ℕ) (z : Fin k → Z) :
    contrast N w (fun c => η c-r*ζ c) k z = contrast N w η k z-r*contrast N w ζ k z := by
  unfold contrast
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem energy_nonneg (η : C → ℝ) (k : ℕ) : 0 ≤ energy N ν w η k :=
  expect_nonneg _ fun _ => sq_nonneg _

theorem energy_succ (η : C → ℝ) (k : ℕ) : energy N ν w η (k+1) =
    (FiniteLaw.pi fun _ : Fin k => ν).expect fun z => ν.expect fun y =>
      contrast N w η (k+1) (Fin.cons (α := fun _ => Z) y z)^2 :=
  Twin.expect_cons_family (fun _ : Fin (k+1) => ν) _

section coarse
variable (g : Z → I)
  (hg : ∀ i c, ∑ z, ν.weight z*(w z).val c*(open scoped Classical in
    if g z = i then 1 else 0) = μ.weight i*(w' i).val c)

include hg in
theorem coarse_field (c : C) (i : I) : ∑ z, ν.weight z*N.field c (w z)*(open scoped Classical in
    if g z = i then 1 else 0) = μ.weight i*N.field c (w' i) := by
  classical
  have h₁ (z : Z) : ν.weight z*N.field c (w z)*(if g z = i then (1:ℝ) else 0) =
      ∑ e, N.kernel c e*(ν.weight z*(w z).val e*(if g z = i then 1 else 0)) := by
    simp only [SBM.field,linearTest,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h₂ : ∑ z, ν.weight z*N.field c (w z)*(if g z = i then (1:ℝ) else 0) =
      μ.weight i*N.field c (w' i) := by
    simp only [h₁]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h₃ (e : C) : ∑ z, ν.weight z*(w z).val e*(if g z = i then (1:ℝ) else 0) =
        μ.weight i*(w' i).val e := by
      rw [← hg i e]
    simp only [h₃,SBM.field,linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [← h₂]

include hg in
theorem coarse_mass (i : I) : ∑ z, ν.weight z*(open scoped Classical in
    if g z = i then 1 else 0) = μ.weight i := by
  classical
  have h₁ (z : Z) : ν.weight z*(if g z = i then (1:ℝ) else 0) =
      ∑ e, ν.weight z*(w z).val e*(if g z = i then 1 else 0) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,(w z).property.2,mul_one]
  have h₂ : ∑ z, ν.weight z*(if g z = i then (1:ℝ) else 0) = μ.weight i := by
    simp only [h₁]
    rw [Finset.sum_comm]
    have h₃ (e : C) : ∑ z, ν.weight z*(w z).val e*(if g z = i then (1:ℝ) else 0) =
        μ.weight i*(w' i).val e := by
      rw [← hg i e]
    simp only [h₃]
    rw [← Finset.mul_sum,(w' i).property.2,mul_one]
  rw [← h₂]

include hg in
/-- Joining marks does not raise the mean square. -/
theorem energy_coarse (η : C → ℝ) (k : ℕ) : energy N μ w' η k ≤ energy N ν w η k := by
  classical
  let φ := fun (i : Fin k → I) (z : Fin k → Z) =>
    ∏ j, ν.weight (z j)*(if g (z j) = i j then (1:ℝ) else 0)
  have hφ (i z) : 0 ≤ φ i z := Finset.prod_nonneg fun j _ =>
    mul_nonneg (ν.nonneg _) (by split <;> norm_num)
  have h₁ (i : Fin k → I) : ∑ z, φ i z = ∏ j, μ.weight (i j) := by
    have := (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Z))
      fun j z => ν.weight z*(if g z = i j then (1:ℝ) else 0)).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← coarse_mass g hg (i j)]
  have h₂ (i : Fin k → I) : ∑ z, φ i z*contrast N w η k z =
      (∏ j, μ.weight (i j))*contrast N w' η k i := by
    have h₃ (c : C) : ∑ z, φ i z*∏ j, N.field c (w (z j)) =
        (∏ j, μ.weight (i j))*∏ j, N.field c (w' (i j)) := by
      have := (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Z))
        fun j z => ν.weight z*N.field c (w z)*(if g z = i j then (1:ℝ) else 0)).symm
      rw [Fintype.piFinset_univ] at this
      rw [← Finset.prod_mul_distrib]
      refine Eq.trans ?_ (this.trans (Finset.prod_congr rfl fun j _ => ?_))
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by ring
      · rw [← coarse_field (N := N) g hg c (i j)]
    unfold contrast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e (z : Fin k → Z) : φ i z*(η c*∏ j, N.field c (w (z j))) =
        η c*(φ i z*∏ j, N.field c (w (z j))) := by ring
    simp only [e]
    rw [← Finset.mul_sum,h₃]
    ring
  have h₃ (i : Fin k → I) : (∏ j, μ.weight (i j))*contrast N w' η k i^2 ≤
      ∑ z, φ i z*contrast N w η k z^2 := by
    let a := ∏ j, μ.weight (i j)
    have ha : 0 ≤ a := Finset.prod_nonneg fun j _ => μ.nonneg _
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Z))
      (fun z => √(φ i z)) (fun z => √(φ i z)*contrast N w η k z)
    have e₁ (z) : √(φ i z)*(√(φ i z)*contrast N w η k z) = φ i z*contrast N w η k z := by
      rw [← mul_assoc,Real.mul_self_sqrt (hφ i z)]
    have e₂ (z) : (√(φ i z)*contrast N w η k z)^2 = φ i z*contrast N w η k z^2 := by
      rw [mul_pow,Real.sq_sqrt (hφ i z)]
    simp only [e₁,e₂,Real.sq_sqrt (hφ i _)] at hc
    rw [h₂,h₁] at hc
    change (a*contrast N w' η k i)^2 ≤ a*_ at hc
    change a*contrast N w' η k i^2 ≤ _
    rcases ha.eq_or_lt with h | h
    · rw [← h,zero_mul]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hφ i z) (sq_nonneg _)
    · refine le_of_mul_le_mul_left ?_ h
      exact le_trans (le_of_eq (by ring)) hc
  change ∑ i, (∏ j, μ.weight (i j))*contrast N w' η k i^2 ≤
    ∑ z, (∏ j, ν.weight (z j))*contrast N w η k z^2
  refine (Finset.sum_le_sum fun i _ => h₃ i).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single fun j => g (z j)]
  · simp [φ]
  · intro i _ hi
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])
  · simp

end coarse

section separate

/-- Products of at most as many fields as there are classes determine a signed
measure on the classes. -/
theorem contrast_zero (hμ : ∀ i, 0 < μ.weight i)
    (hs : ∀ c e : C, c ≠ e → ∃ i, N.field c (w' i) ≠ N.field e (w' i)) {η : C → ℝ}
    (h : ∀ k ≤ Fintype.card C, energy N μ w' η k = 0) : η = 0 := by
  have h₀ (k : ℕ) (hk : k ≤ Fintype.card C) (z : Fin k → I) : contrast N w' η k z = 0 := by
    have h₁ := h k hk
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg
      ((FiniteLaw.pi fun _ : Fin k => μ).nonneg z) (sq_nonneg (contrast N w' η k z))).mp h₁ z
        (Finset.mem_univ z)
    have h₃ : 0 < (FiniteLaw.pi fun _ : Fin k => μ).weight z := by
      change 0 < ∏ i, μ.weight (z i)
      exact Finset.prod_pos fun i _ => hμ _
    exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h₂).resolve_left h₃.ne')
  funext c₀
  choose i hi using fun e : C => show ∃ i, e ≠ c₀ → N.field c₀ (w' i) ≠ N.field e (w' i) from by
    by_cases he : e = c₀
    · have : Nonempty I := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        have := μ.total
        simp at this
      exact ⟨Classical.arbitrary I,fun h => (h he).elim⟩
    · obtain ⟨i,hi⟩ := hs c₀ e (Ne.symm he)
      exact ⟨i,fun _ => hi⟩
  let ζ := fun (T : Finset C) (c : C) => η c*∏ e ∈ T, (N.field c (w' (i e))-N.field e (w' (i e)))
  have main (T : Finset C) : ∀ k, k+T.card ≤ Fintype.card C → ∀ z : Fin k → I,
      contrast N w' (ζ T) k z = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      intro k hk z
      have : ζ ∅ = η := by funext c; simp [ζ]
      rw [this]
      exact h₀ k (by simpa using hk) z
    | insert e T he ih =>
      intro k hk z
      rw [Finset.card_insert_of_notMem he] at hk
      have e₁ : ζ (insert e T) = fun c => ζ T c*N.field c (w' (i e))-
          N.field e (w' (i e))*ζ T c := by
        funext c
        simp only [ζ]
        rw [Finset.prod_insert he]
        ring
      rw [e₁,contrast_sub (fun c => ζ T c*N.field c (w' (i e))) (ζ T),← contrast_cons,
        ih (k+1) (by omega),ih k (by omega)]
      ring
  have h₁ := main (Finset.univ.erase c₀) 0 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega) Fin.elim0
  unfold contrast at h₁
  rw [Finset.sum_eq_single c₀] at h₁
  · simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,ζ] at h₁
    refine (mul_eq_zero.mp h₁).resolve_right ?_
    exact Finset.prod_ne_zero_iff.mpr fun e he =>
      sub_ne_zero.mpr (hi e (Finset.ne_of_mem_erase he))
  · intro c _ hc
    have : ∏ e ∈ Finset.univ.erase c₀, (N.field c (w' (i e))-N.field e (w' (i e))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc,Finset.mem_univ c⟩) (sub_self _)
    simp [ζ,this]
  · simp

theorem energy_continuous (k : ℕ) : Continuous fun η : C → ℝ => energy N μ w' η k := by
  unfold energy contrast expect
  fun_prop

theorem energy_scale (η : C → ℝ) (r : ℝ) (k : ℕ) :
    energy N μ w' (fun c => r*η c) k = r^2*energy N μ w' η k := by
  unfold energy
  rw [← expect_mul_left]
  refine expect_congr _ fun z => ?_
  have : contrast N w' (fun c => r*η c) k z = r*contrast N w' η k z := by
    unfold contrast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this,mul_pow]

/-- The mean squares control all signed measures on the classes. -/
theorem contrast_lower (hμ : ∀ i, 0 < μ.weight i)
    (hs : ∀ c e : C, c ≠ e → ∃ i, N.field c (w' i) ≠ N.field e (w' i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : C → ℝ, r*∑ c, η c^2 ≤
      ∑ k ∈ Finset.range (Fintype.card C+1), energy N μ w' η k := by
  let F := fun η : C → ℝ => ∑ k ∈ Finset.range (Fintype.card C+1), energy N μ w' η k
  have hF : Continuous F := continuous_finsetSum _ fun k _ => energy_continuous k
  let S := {η : C → ℝ | ∑ c, η c^2 = 1}
  have hc : IsCompact S := by
    have h₁ : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    refine (isCompact_univ_pi fun _ : C => isCompact_Icc (a := (-1:ℝ)) (b := 1)).of_isClosed_subset
      h₁ fun η hη c _ => ?_
    have h₂ : η c^2 ≤ 1 := (Finset.single_le_sum (fun c _ => sq_nonneg (η c))
      (Finset.mem_univ c)).trans_eq hη
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h₂)
  have hn : S.Nonempty := by
    let c₀ := Classical.arbitrary C
    refine ⟨fun c => if c = c₀ then 1 else 0,?_⟩
    change ∑ c, (if c = c₀ then (1:ℝ) else 0)^2 = 1
    simp
  obtain ⟨ζ,hζ,hmin⟩ := hc.exists_isMinOn hn hF.continuousOn
  have hp : 0 < F ζ := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => energy_nonneg _ _) fun he => ?_
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => energy_nonneg (N := N) (ν := μ)
      (w := w') ζ k).mp he.symm
    have h₂ := contrast_zero hμ hs fun k hk => h₁ k (Finset.mem_range.mpr (by omega))
    have h₃ : ∑ c, ζ c^2 = 1 := hζ
    rw [h₂] at h₃
    simp at h₃
  refine ⟨F ζ,hp,fun η => ?_⟩
  let r := √(∑ c, η c^2)
  have hr : r^2 = ∑ c, η c^2 := Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg _)
  rw [← hr]
  rcases (Real.sqrt_nonneg (∑ c, η c^2)).eq_or_lt with h | h
  · change 0 = r at h
    rw [← h]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact Finset.sum_nonneg fun k _ => energy_nonneg _ _
  · change 0 < r at h
    have h₁ : (fun c => r⁻¹*η c) ∈ S := by
      change ∑ c, (r⁻¹*η c)^2 = 1
      simp only [mul_pow]
      rw [← Finset.mul_sum,← hr]
      field_simp
    have h₂ : F ζ ≤ F fun c => r⁻¹*η c := hmin h₁
    have h₃ : F (fun c => r⁻¹*η c) = (r⁻¹)^2*F η := by
      simp only [F,energy_scale]
      rw [Finset.mul_sum]
    rw [h₃] at h₂
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)
    have h₅ : (r⁻¹)^2*F η*r^2 = F η := by field_simp
    rwa [h₅] at h₄

end separate

end Marks
end Visibility

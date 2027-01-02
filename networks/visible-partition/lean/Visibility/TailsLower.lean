module
public import Visibility.TailsGoal
public import Visibility.GroupsTargets

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The mean information of the marks, once a layer of them and any further data are
seen, stays above its mean before the layer, except with an exponentially small
probability. -/

set_option linter.unusedSectionVars false

namespace SBM
open Real MarkFlow Tails Side Pin
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

/-- After a layer of marks and any further data the mean information of the marks is
not much below its expectation before the layer. -/
theorem lower_tail (M : SBM L) {T D B ε : ℝ} (hT : 0 < T) (hD : 1 ≤ D) (hB : 0 < B)
    (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y Z S : Type*} [Fintype Y] [Fintype Z] [Fintype S] (W : Side L Y) (G : Side L Z)
        (V : Side L S), W.Ratio D → (∀ a z, |G.direct a z| ≤ B) →
        ((W.append G).append V).fullEval M (n := n) t (hit fun P => G.average (emp P) ≤
          W.fullEval M (n := n) t (fun Q => G.average (emp Q))-ε) ≤ exp (-(c*n)) := by
  obtain ⟨d₀,b,hd₀,hb,hw₀⟩ := M.two_sided_bound
  let d := min d₀ 1
  have hd : 0 < d := lt_min hd₀ one_pos
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hM (a i) : M.kernel a i ∈ Set.Icc d b := ⟨(min_le_left _ _).trans (hw₀ a i).1,(hw₀ a i).2⟩
  have hub (a i) := (hM a i).2
  let D' := log D+B
  have hlog : 0 ≤ log D := log_nonneg hD
  have hD' : 0 < D' := by unfold D'; linarith
  let N := noiseRate T b d D'
  let δ := noiseRange b d D'
  have hwd := GraphKL.width_pos hd hb₀
  have hN : 0 ≤ N := by unfold N noiseRate expRate; positivity
  have hδ : 0 < δ := by unfold δ noiseRange; positivity
  let u := min δ (ε/(8*(N+B^2+1)))
  have hu : 0 < u := lt_min hδ (by positivity)
  have hu₁ : u ≤ δ := min_le_left _ _
  have hu₂ : (2*N+2*B^2)*u ≤ ε/4 := by
    have : u ≤ ε/(8*(N+B^2+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let c := u*ε/12
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : c/u = ε/12 := by unfold c; field_simp
  refine ⟨c,hc,?_⟩
  filter_upwards [small_eventually hT hb] with n hn _ t ht Y Z S _ _ _ W G V hW hG
  have hn₀ := hn.1
  have sm : Binary.Small (t/n) b :=
    hn.2.reduce (div_pos ht.1 hn₀) (div_le_div_of_nonneg_right ht.2 hn₀.le)
  let P := M.iid n
  let a₀ : L := Classical.arbitrary L
  let R := rebase W a₀
  have hR : ∀ a y, |R.direct a y| ≤ log D := rebase_direct W a₀ hD hW
  let A := R.data M sm hub
  let U := fun i : Fin n => G.atLabel i
  let E := V.column n
  have hrate : n*noiseRate t b d D' ≤ n*N :=
    mul_le_mul_of_nonneg_left (rate_mono ht.1.le ht.2 hb₀ hd hD'.le) hn₀.le
  have l₀ : Light P A (n*N) δ := (R.data_light M hn₀ hd hd₁ sm hM hD'
    fun a y => (hR a y).trans (by unfold D'; linarith)).mono hrate le_rfl
  have l₁ : Light P (A.append (tensor U)) (n*N) δ :=
    (((R.append G).data_light M hn₀ hd hd₁ sm hM hD'
      (append_direct R G hR hG)).mono hrate le_rfl).iso (R.layer M G sm hub)
  let K := ((A.append (tensor U)).append E).kernel
  let O := P.output K
  let m := W.fullEval M (n := n) t fun Q => G.average (emp Q)
  let g := fun z => hit (fun Q => G.average (emp Q) ≤ m-ε) (P.posterior K z)
  have hg (z) : g z ∈ Set.Icc (0:ℝ) 1 := hit_mem _ _
  have hmass : ((W.append G).append V).fullEval M (n := n) t
      (hit fun Q => G.average (emp Q) ≤ m-ε) = O.expect g := by
    rw [((W.append G).append V).data_graph M sm hub,
      ← (((W.layer M G sm hub).prod (Iso.refl E)).trans
        ((W.append G).layer M V sm hub)).condition_eq]
    rfl
  have hmean : n*m ≤ condition A.kernel (tensor U).info P := by
    have h₁ : m = condition A.kernel (fun Q => G.average (emp Q)) P := W.data_graph M sm hub _
    rw [h₁]
    unfold condition
    rw [← expect_mul_left]
    exact expect_mono _ fun y => G.column_lower _
  change ((W.append G).append V).fullEval M (n := n) t
      (hit fun Q => G.average (emp Q) ≤ m-ε) ≤ _
  rw [hmass]
  by_contra! hlt
  have hm : 0 < O.expect g := (exp_pos _).trans hlt
  have key := backward A U E (P := P) (N := n*N) (δ := δ) (η := c*n) (u := u) (B := B) (g := g)
    hg hlt.le l₀ l₁ hB (fun i Q y => (G.atLabel i).score_le Q (fun x y => hG (x i) y) y) hu hu₁
  have hmiss : 0 ≤ O.expect fun z => g z*missed A U E P z :=
    expect_nonneg _ fun z => mul_nonneg (hg z).1
      (Finset.sum_nonneg fun i _ => kl_nonneg ((U i).output_pos _) ((U i).output_pos _))
  have low : O.expect (fun z => g z*∑ i, (U i).info (P.posterior K z)) ≤
      O.expect g*(n*(m-ε)) := by
    rw [← expect_mul_right]
    refine expect_mono _ fun z => ?_
    rw [G.sum_info]
    change hit (fun Q => G.average (emp Q) ≤ m-ε) (P.posterior K z)*_ ≤
      hit (fun Q => G.average (emp Q) ≤ m-ε) (P.posterior K z)*_
    unfold hit
    split
    · rename_i hx
      rw [one_mul,one_mul]
      exact mul_le_mul_of_nonneg_left hx hn₀.le
    · simp
  have h₁ := (le_add_of_nonneg_right hmiss).trans (key.trans low)
  have h₂ := le_of_mul_le_mul_left h₁ hm
  have h₃ : 2*(n*N*u+c*n/u)+(n*(2*B^2)*u+c*n/u) = n*((2*N+2*B^2)*u+3*(c/u)) := by
    field_simp
    ring
  rw [h₃,hc₂] at h₂
  have h₄ : n*((2*N+2*B^2)*u+3*(ε/12)) ≤ n*(ε/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hn₀.le
  have h₅ : 0 < n*(ε/2) := by positivity
  linarith

end SBM

namespace SBM
open MarkFlow Tails Pin
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

/-- The same for a layer of noisy classes that is not too thin. -/
theorem class_lower {C : Type u} [Fintype C] [DecidableEq C] [Nonempty C] (M : SBM L)
    (π : Grouping L C) {T D ε r : ℝ} (hT : 0 < T) (hD : 1 ≤ D) (hε : 0 < ε) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y S : Type*} [Fintype Y] [Fintype S] (W : Side L Y) (V : Side L S), W.Ratio D →
        ∀ {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1), r ≤ z →
        ((W.append (gate (Side.classNoise π) hz)).append V).fullEval M (n := n) t
          (hit fun P => (Side.classNoise π).average (emp P) ≤
            W.fullEval M (n := n) t (fun Q => (Side.classNoise π).average (emp Q))-ε) ≤
          Real.exp (-(c*n)) := by
  obtain ⟨c,hc,h⟩ := M.lower_tail hT hD one_pos (mul_pos hr hε)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn _ t ht Y S _ _ W V hW z hz hrz
  refine le_trans ?_ (hn t ht W (gate (Side.classNoise π) hz) V hW (thin_direct π.val hz))
  apply Side.full_mono
  intro P
  have h₁ : W.fullEval M (n := n) t (fun Q => (gate (Side.classNoise π) hz).average (emp Q)) =
      z*W.fullEval M (n := n) t (fun Q => (Side.classNoise π).average (emp Q)) := by
    unfold Side.fullEval condition
    simp only [gate_average,expect_mul_left]
  have h₂ : (Side.classNoise π).average (emp P) ≤
      W.fullEval M (n := n) t (fun Q => (Side.classNoise π).average (emp Q))-ε →
      (gate (Side.classNoise π) hz).average (emp P) ≤
        W.fullEval M (n := n) t (fun Q => (gate (Side.classNoise π) hz).average (emp Q))-r*ε := by
    intro h
    rw [h₁,gate_average]
    have h₃ := mul_le_mul_of_nonneg_left h hz.1.le
    have h₄ := mul_le_mul_of_nonneg_right hrz hε.le
    linarith
  unfold hit
  split_ifs with a₁ a₂ a₂
  · exact le_rfl
  · exact absurd (h₂ a₁) a₂
  · exact zero_le_one
  · exact le_rfl

end SBM
end Visibility

module
public import Visibility.AtomMargin

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {C : Type*} [Fintype C]

/-- A decoder uses unweighted observed moments only. Signed moments and
the true locations are quantified over for its performance guarantee. -/
theorem decoder {p w : C → ℝ} (hp : ∀ a, 0 < p a) (hw : ∃ a, w a ≠ 0)
    {K : Set (C → ℝ)} (hk : IsCompact K) (hi : ∀ x ∈ K, Function.Injective x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (I : Type*) [Fintype I] [Nonempty I],
    ∃ D : (I → Orders C → ℝ) → I × Coeff C,
      ∀ (A B : I → Orders C → ℝ) (Y : I → C → ℝ), (∀ i, Y i ∈ cube C) →
        (∃ i, Y i ∈ K) →
        (∑ i, (discrepancy (profile p (Y i)) (A i) +
          discrepancy (B i) (profile w (Y i)))) ≤ ε →
        ε < |combine (B (D A).1) (D A).2.val| := by
  classical
  obtain ⟨δ,hδ,F,h⟩ := profile_margin hp hw hk hi
  let ε := δ/5
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro I instI nonI
  let Valid := fun (A : I → Orders C → ℝ) (v : I × Coeff C) =>
    ∀ y ∈ cube C, δ - ε ≤ discrepancy (profile p y) (A v.1) + |combine (profile w y) v.2.val|
  let d : I × Coeff C := ⟨Classical.arbitrary I,⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩
  let D := fun A => if h : ∃ v, Valid A v then Classical.choose h else d
  refine ⟨D,?_⟩
  intro A B Y hY hK herr
  have ht (i : I) : discrepancy (profile p (Y i)) (A i) +
      discrepancy (B i) (profile w (Y i)) ≤ ε := by
    apply le_trans _ herr
    exact Finset.single_le_sum (f := fun i => discrepancy (profile p (Y i)) (A i) +
      discrepancy (B i) (profile w (Y i))) (fun _ _ =>
        add_nonneg (discrepancy_pos _ _) (discrepancy_pos _ _)) (Finset.mem_univ _)
  have hd : Valid A (D A) := by
    obtain ⟨i,hYi⟩ := hK
    obtain ⟨c,_,hc⟩ := h _ hYi
    have hv : ∃ v, Valid A v := by
      refine ⟨(i,c),fun y hy => ?_⟩
      have hl := discrepancy_triangle (profile p (Y i)) (A i) (profile p y)
      dsimp only
      linarith [hc y hy,ht i,discrepancy_pos (B i) (profile w (Y i))]
    rw [show D A = Classical.choose hv from dite_eq_left hv]
    exact Classical.choose_spec hv
  let i := (D A).1
  let c := (D A).2
  have ha : δ - ε ≤ discrepancy (profile p (Y i)) (A i) +
      |combine (profile w (Y i)) c.val| := hd _ (hY i)
  have hb := (abs_sub_abs_le_abs_sub (combine (profile w (Y i)) c.val) (combine (B i) c.val))
  rw [abs_sub_comm (combine (profile w (Y i)) _)] at hb
  have hc := hb.trans (combine_le c _ _)
  change ε < |combine (B i) c.val|
  have : δ = 5*ε := by unfold ε; ring
  linarith [ht i]

end ScoreTest
end Visibility

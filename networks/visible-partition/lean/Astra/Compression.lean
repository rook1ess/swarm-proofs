module

public import Astra.FixedProbes

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw
variable {L : Type} [Fintype L] {D : Evaluator L} {a b : ℝ}

def normalizeEval (D : Evaluator L) (a : ℝ) : Evaluator L := fun f => D f / a

theorem Limited.normalize (h : Limited D) (a : ℝ) : Limited (normalizeEval D a) := by
  constructor
  · intro f g hf hg u v
    unfold normalizeEval
    rw [h.1 _ _ hf hg]
    ring
  obtain ⟨M,hM⟩ := h.2
  refine ⟨M/|a|,fun f hf hv => ?_⟩
  rw [normalizeEval,abs_div]
  exact div_le_div_of_nonneg_right (hM _ hf hv) (abs_nonneg _)

theorem SampleBound.normalize (h : SampleBound D a b) (ha : 0 < a) :
    SampleBound (normalizeEval D a) 1 b := by
  intro k f hf
  rw [normalizeEval,abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul,mul_comm]
  exact h k f hf

namespace Sym
variable [Nontrivial L] (S : Sym L)
def testsTotal (D : Evaluator L) (F : Finset (Direction L Bool)) :=
  |D (fun _ => 1)| + ∑ a : L, |D (fun u => u.val a)| + ∑ R ∈ F, |D (S.probe R.law)|

omit [Nontrivial L] in
theorem total_pos (D : Evaluator L) (F : Finset (Direction L Bool)) : 0 ≤ S.testsTotal D F := by
  unfold testsTotal
  positivity

omit [Nontrivial L] in
theorem total_quiet (D : Evaluator L) (F : Finset (Direction L Bool)) :
    S.Quiet D F (S.testsTotal D F) := by
  unfold Quiet testsTotal
  refine ⟨?_,fun a => ?_,fun R hR => ?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
    exact Finset.single_le_sum (f := fun a : L => |D (fun u => u.val a)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact Finset.single_le_sum (f := fun R : Direction L Bool => |D (S.probe R.law)|)
      (fun _ _ => abs_nonneg _) hR

theorem compress {C : ℝ} (hC : 1 ≤ C) :
    ∃ (F : Finset (Direction L Bool)) (B : ℝ), 0 < B ∧
    ∀ D : Evaluator L, Limited D → ∀ U : ℝ, 0 ≤ U → S.Improves D C U →
      sizeAt S.testBase D ≤ U+B*S.testsTotal D F := by
  obtain ⟨K,hK⟩ := S.finite_order hC
  obtain ⟨F,ε,hε,hF⟩ := S.fixed_probes K
  refine ⟨F,1/ε,by positivity,?_⟩
  intro D hd U hU hh
  let a := sizeAt S.testBase D
  by_contra! hn
  have hp := S.total_pos D F
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hn
  have ht : S.testsTotal D F ≤ ε*a := by
    have hi : 1/ε*S.testsTotal D F < a := by unfold a; linarith
    rw [one_div,inv_mul_lt_iff₀ hε] at hi; exact hi.le
  have hq : S.Quiet (normalizeEval D a) F ε := by
    have he (f : Msg L → ℝ) (hf : |D f| ≤ S.testsTotal D F) :
        |normalizeEval D a f| ≤ ε := by
      rw [normalizeEval,abs_div,abs_of_pos ha,div_le_iff₀ ha]
      exact hf.trans ht
    obtain ⟨hm,hb,hr⟩ := S.total_quiet D F
    exact ⟨he _ hm,fun i => he _ (hb i),fun R hR => he _ (hr R hR)⟩
  rcases hK D hd U hU hh with h|⟨k,hk,f,hf,hu⟩
  · exact hn.not_ge (h.trans (le_add_of_nonneg_right (by positivity)))
  have hl := hF _ (hd.normalize a) ((hd.attain S.base_gt.le).normalize ha) hq f (hf.pad hk.le)
  rw [normalizeEval,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hl
  unfold a at hl; linarith

theorem read_compression [DecidableEq L] {T : ℝ} (hT : 0 ≤ T) :
    ∃ (F : Finset (Direction L Bool)) (B : ℝ), 0 < B ∧
    ∀ (D : Evaluator L), Limited D → ∀ t ∈ Set.Icc (0:ℝ) T, ∀ μ ν : Law L,
      (∀ f, Continuous f → |gapEval μ ν f| ≤ |D f|) →
      sizeAt S.testBase D ≤ sizeAt S.residualRate (S.remainderEval D t μ ν) +
        B*S.testsTotal D F := by
  obtain ⟨F,B,hB,h⟩ := S.compress (S.improveCost_ge hT)
  exact ⟨F,B,hB,fun D hd t ht μ ν hf => h D hd _
    ((S.remainder_limited hd ht.1 μ ν).size_nonneg S.residual_gt.le)
    (S.improves_read hd ht hf le_rfl)⟩

end Sym
end Astra

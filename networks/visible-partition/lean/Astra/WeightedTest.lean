module

public import Astra.SampleChannel

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type} [Fintype L]

theorem LinearEval.scale {D : Evaluator L} (hd : LinearEval D) {f : Msg L → ℝ}
    (hf : Continuous f) (c : ℝ) : D (fun u => c*f u) = c*D f := by
  simpa only [zero_mul,add_zero] using! hd f f hf hf c 0

theorem LinearEval.plus {D : Evaluator L} (hd : LinearEval D) {f g : Msg L → ℝ}
    (hf : Continuous f) (hg : Continuous g) : D (fun u => f u + g u) = D f+D g := by
  simpa only [one_mul] using! hd f g hf hg 1 1

def gapEval (μ ν : Law L) : Evaluator L := fun f =>
  (∫ u, f u ∂μ.toMeasure) - ∫ u, f u ∂ν.toMeasure

theorem linear_gap (μ ν : Law L) : LinearEval (gapEval μ ν) := by
  intro f g hf hg a b
  simp only [gapEval,integral_add ((compact_int hf).const_mul _) ((compact_int hg).const_mul _),
    integral_const_mul]
  ring

namespace Sym
variable (S : Sym L) {A r : ℝ} {D : Evaluator L} {k : ℕ} {f : Msg L → ℝ}

def weightTest (x : Msg L) (f : Msg L → ℝ) (u : Msg L) :=
  S.link u x * f (S.revise u x)

def weighted (D : Evaluator L) (x : Msg L) : Evaluator L := fun f => D (S.weightTest x f)

def TestedBound (D : Evaluator L) (A r : ℝ) := ∀ x, SampleBound (S.weighted D x) A r

theorem weight_cont (x : Msg L) (hf : Continuous f) : Continuous (S.weightTest x f) :=
  (S.link_cont.comp (continuous_id.prodMk continuous_const)).mul
    (hf.comp (S.revise_cont.comp (continuous_id.prodMk continuous_const)))

theorem weighted_linear (hd : LinearEval D) (x : Msg L) : LinearEval (S.weighted D x) := by
  intro f g hf hg a b
  unfold weighted
  rw [← hd _ _ (S.weight_cont x hf) (S.weight_cont x hg)]
  congr 1
  ext u
  simp only [weightTest]
  ring

theorem TestedBound.raw [Nonempty L] (hb : S.TestedBound D A r) : SampleBound D A r := by
  intro k f hf
  have hh := hb (origin L) k f hf
  unfold weighted weightTest at hh
  simpa only [link_origin,revise_trivial,one_mul] using! hh

theorem weight_chain (x y u : Msg L) (f : Msg L → ℝ) :
    S.link x u * S.weightTest y f (S.revise x u) =
      S.link x y * (S.link (S.revise x y) u * f (S.revise (S.revise x y) u)) := by
  unfold weightTest
  rw [← mul_assoc,double_swap,revise_swap,mul_assoc]

variable [Nontrivial L] [DecidableEq L]

theorem child_contract (hd : LinearEval D) (hb : S.TestedBound D A r)
    (hf : SampleTest k f) (x : Msg L) :
    |D (fun u => S.link x u*f (S.revise x u))| ≤
      A*(S.share+(1-S.share)*r)^k := by
  obtain ⟨T,Q,ht,he⟩ := S.child_channel x
  have hh := ht.contract (S.weighted_linear hd x) (hb x) hf
  unfold weighted weightTest at hh
  simp only [← he] at hh
  simp_rw [S.link_comm x]
  exact hh

theorem weighted_contract (hd : LinearEval D) (hb : S.TestedBound D A r)
    (hf : SampleTest k f) (x y : Msg L) :
    |D (fun u => S.link x u*S.weightTest y f (S.revise x u))| ≤
      S.link x y*(A*(S.share+(1-S.share)*r)^k) := by
  simp_rw [weight_chain]
  have hh : Continuous (fun u => S.link (S.revise x y) u * f (S.revise (S.revise x y) u)) :=
    S.advanceTest_right ⟨f,hf.cont⟩ (S.revise x y)
  rw [hd.scale hh,abs_mul,abs_of_pos (S.link_pos _ _)]
  exact mul_le_mul_of_nonneg_left (S.child_contract hd hb hf _) (S.link_pos _ _).le

end Sym
end Astra

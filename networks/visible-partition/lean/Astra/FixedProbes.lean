module

public import Astra.MixedTests
public import Astra.Window

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
variable {L : Type} [Fintype L]

theorem SampleTest.pad {k m : ℕ} {f : Msg L → ℝ} (h : SampleTest k f) (hm : k ≤ m) :
    SampleTest m f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem dies_of_bound {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (hg : Tendsto g l (𝓝 0))
    (h : ∀ᶠ i in l, |f i| ≤ g i) : Dies l f := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,hg.eventually_le_const (half_pos hε)] with i hi hh
  rw [Real.dist_eq,sub_zero]
  exact hi.trans_lt (hh.trans_lt (half_lt_self hε))

namespace Sym
variable [Nontrivial L] (S : Sym L)

def Quiet (D : Evaluator L) (F : Finset (Direction L Bool)) (ε : ℝ) : Prop :=
  |D (fun _ => 1)| ≤ ε ∧ (∀ a : L, |D (fun u => u.val a)| ≤ ε) ∧
    ∀ R ∈ F, |D (S.probe R.law)| ≤ ε

theorem fixed_probes (K : ℕ) :
    ∃ (F : Finset (Direction L Bool)) (ε : ℝ), 0 < ε ∧
    ∀ D : Evaluator L, Limited D → SampleBound D 1 S.testBase → S.Quiet D F ε →
      ∀ f, SampleTest K f → |D f| ≤ 1/2 := by
  classical
  by_contra! h
  let I := Finset (Direction L Bool) × ℕ
  let b (i : I) := 1/((i.2+1:ℕ):ℝ)
  have he (i : I) := h i.1 (b i) (by unfold b; positivity)
  choose D hd hb hq f hf hv using he
  have hs : Tendsto b atTop (𝓝 0) :=
    (tendsto_size.const_div_atTop 1).comp (show Tendsto (fun i : I => i.2) atTop atTop from
      tendsto_atTop.2 fun n => (eventually_ge_atTop ((∅,n) : I)).mono fun _ hi => hi.2)
  have hi : S.Invisible atTop D := by
    refine ⟨hd,hb,?_,dies_of_bound hs (Eventually.of_forall fun i => (hq i).1),
      fun a => dies_of_bound hs (Eventually.of_forall fun i => (hq i).2.1 a)⟩
    intro R
    apply dies_of_bound hs
    filter_upwards [eventually_ge_atTop (({R},0) : I)] with i hi
    exact (hq i).2.2 R (hi.1 (Finset.mem_singleton_self R))
  have ht : Tendsto (fun i => D i (f i)) atTop (𝓝 0) := hi.test K f hf
  obtain ⟨i,hh⟩ := (Metric.tendsto_nhds.mp ht (1/2) (by norm_num)).exists
  rw [Real.dist_eq,sub_zero] at hh
  exact (hv i).not_ge hh.le

end Sym
end Astra

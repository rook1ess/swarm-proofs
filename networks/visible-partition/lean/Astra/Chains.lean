module

public import Astra.Statement

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter Topology

variable {L : Type*} [Fintype L]

theorem Refines.limit {I : Type*} {l : Filter I} [l.NeBot]
    {m p : I → Balanced L} {μ ν : Balanced L}
    (hm : Tendsto m l (𝓝 μ)) (hp : Tendsto p l (𝓝 ν))
    (h : ∀ᶠ i in l, Refines (m i).val (p i).val) : Refines μ.val ν.val := by
  intro f hf
  have hc : Continuous (fun v : Balanced L => ∫ x, f x ∂v.val.toMeasure) :=
    (law_cont hf.1).comp continuous_subtype_val
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hm)
    (hc.continuousAt.tendsto.comp hp) (h.mono fun i hi => hi f hf)

theorem chain_converges {I : Type*} [Preorder I] [(atTop : Filter I).NeBot]
    (m : I → Balanced L)
    (h : (∀ i j, i ≤ j → Refines (m i).val (m j).val) ∨
         (∀ i j, i ≤ j → Refines (m j).val (m i).val)) :
    ∃ x : Balanced L, Tendsto m atTop (𝓝 x) := by
  let U := Ultrafilter.of (atTop : Filter I)
  let x := (U.map m).lim
  have hx : Tendsto m (U : Filter I) (𝓝 x) := (U.map m).le_nhds_lim
  have h₀ : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  refine ⟨x,?_⟩
  rw [tendsto_iff_ultrafilter]
  intro V hV
  let y := (V.map m).lim
  have hy : Tendsto m (V : Filter I) (𝓝 y) := (V.map m).le_nhds_lim
  have eq : x = y := by
    apply Subtype.ext
    rcases h with h|h
    · have hmx (i : I) : Refines (m i).val x.val :=
        Refines.limit tendsto_const_nhds hx
          (((eventually_ge_atTop i).filter_mono h₀).mono fun j hij => h i j hij)
      have hmy (i : I) : Refines (m i).val y.val :=
        Refines.limit tendsto_const_nhds hy
          (((eventually_ge_atTop i).filter_mono hV).mono fun j hij => h i j hij)
      exact Refines.antisymm (Refines.limit hx tendsto_const_nhds (Eventually.of_forall hmy))
        (Refines.limit hy tendsto_const_nhds (Eventually.of_forall hmx))
    · have hmx (i : I) : Refines x.val (m i).val :=
        Refines.limit hx tendsto_const_nhds
          (((eventually_ge_atTop i).filter_mono h₀).mono fun j hij => h i j hij)
      have hmy (i : I) : Refines y.val (m i).val :=
        Refines.limit hy tendsto_const_nhds
          (((eventually_ge_atTop i).filter_mono hV).mono fun j hij => h i j hij)
      exact Refines.antisymm (Refines.limit tendsto_const_nhds hy (Eventually.of_forall hmx))
        (Refines.limit tendsto_const_nhds hx (Eventually.of_forall hmy))
  rw [eq]; exact hy

namespace Chain

abbrev Profile (L : Type*) [Fintype L] := ℤ → Balanced L

def Le (x y : Profile L) := ∀ i, Refines (x i).val (y i).val
def Decr (x : Profile L) := ∀ i j, i ≤ j → Refines (x j).val (x i).val

theorem Le.refl (x : Profile L) : Le x x := fun _ => Refines.refl _
theorem Le.trans {x y z : Profile L} (h : Le x y) (k : Le y z) : Le x z :=
  fun i => (h i).trans (k i)

theorem limit_inc (x : ℕ → Profile L) (h : ∀ n, Le (x n) (x (n+1))) :
    ∃ y : Profile L, Tendsto x atTop (𝓝 y) := by
  have h' (i : ℤ) (n m : ℕ) (hn : n ≤ m) : Refines (x n i).val (x m i).val := by
    induction m,hn using Nat.le_induction with
    | base => exact Refines.refl _
    | succ m _ ih => exact ih.trans (h m i)
  choose y hy using fun i => chain_converges (fun n => x n i) (Or.inl (h' i))
  exact ⟨y,tendsto_pi_nhds.mpr hy⟩

theorem limit_decr {x : Profile L} (h : Decr x) :
    ∃ μ : Balanced L, Tendsto x atTop (𝓝 μ) :=
  chain_converges x (Or.inr h)

theorem decr_limit {x : ℕ → Profile L} {y : Profile L}
    (h : ∀ n, Decr (x n)) (hy : Tendsto x atTop (𝓝 y)) : Decr y :=
  fun i j hij => Refines.limit (tendsto_pi_nhds.mp hy j) (tendsto_pi_nhds.mp hy i)
    (Eventually.of_forall fun n => h n i j hij)

end Chain
end Astra

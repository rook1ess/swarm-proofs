module
public import Visibility.SideAscent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open MeasureTheory
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y) (M : SBM L)
  {t : ℝ} {μ ν : Law L}

def applySide (x : M.Domain) : M.Domain := ⟨W.fuse x.val,W.fuse_prior x.property⟩

def operator (ht : 0 ≤ t) : M.Domain → M.Domain := W.applySide M ∘ M.iterateBP ht

theorem operator_cont (ht : 0 ≤ t) : Continuous (W.operator M ht) :=
  (Continuous.subtype_mk (W.fuse_cont.comp continuous_subtype_val)
    (fun x : M.Domain => W.fuse_prior x.property)).comp (M.bp_continuous ht)

def Steady (ht : 0 ≤ t) (x : M.Domain) := W.operator M ht x = x

theorem orbit_fixed (ht : 0 ≤ t) (x : M.Domain)
    (ho : Astra.Refines x.val (W.operator M ht x).val ∨ Astra.Refines (W.operator M ht x).val x.val) :
    ∃ y : M.Domain, W.Steady M ht y ∧ W.potential M t x.val ≤ W.potential M t y.val := by
  let T := W.operator M ht
  let a := fun n : ℕ => T^[n] x
  have hs (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have hmono {u v : M.Domain} (h : Astra.Refines u.val v.val) :
      Astra.Refines (T u).val (T v).val := W.update_mono M ht u.property v.property h
  have hdir : (∀ n, Astra.Refines (a n).val (a (n+1)).val) ∨
      (∀ n, Astra.Refines (a (n+1)).val (a n).val) := by
    rcases ho with h|h
    · left
      intro n
      induction n with
      | zero => exact h
      | succ n ih => rw [hs (n+1), hs n]; rw [hs n] at ih; exact hmono ih
    · right
      intro n
      induction n with
      | zero => exact h
      | succ n ih => rw [hs (n+1), hs n]; rw [hs n] at ih; exact hmono ih
  have he (n : ℕ) : W.potential M t (a n).val ≤ W.potential M t (a (n+1)).val := by
    have hc : Astra.Refines (a n).val (a (n+1)).val ∨ Astra.Refines (a (n+1)).val (a n).val :=
      hdir.imp (fun h => h n) (fun h => h n)
    rw [hs] at hc ⊢
    exact W.ascent M ht (a n).property hc
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y := (U.map a).lim
  have hy : Tendsto a (U : Filter ℕ) (𝓝 y) := (U.map a).le_nhds_lim
  have hy' : Tendsto (fun n => a (n+1)) (U : Filter ℕ) (𝓝 (T y)) := by
    simp only [hs]
    exact (W.operator_cont M ht).continuousAt.tendsto.comp hy
  have eq (f : Msg L → ℝ) (hf : Supported f) :
      ∫ v, f v ∂y.val.toMeasure = ∫ v, f v ∂(T y).val.toMeasure := by
    let g := fun m : M.Domain => ∫ v, f v ∂m.val.toMeasure
    have hg : Continuous g := (law_cont hf.1).comp continuous_subtype_val
    apply mono_obs_limit (f := g ∘ a) (Ultrafilter.of_le atTop)
      (hg.continuousAt.tendsto.comp hy) (hg.continuousAt.tendsto.comp hy')
    exact hdir.imp (fun h n => h n f hf) (fun h n => h n f hf)
  have hfix : T y = y := Subtype.ext (Astra.Refines.antisymm
    (fun f hf => (eq f hf).ge) (fun f hf => (eq f hf).le))
  refine ⟨y,hfix,?_⟩
  have hlim := (W.potential_cont M ht).continuousAt.tendsto.comp (continuous_subtype_val.tendsto _ |>.comp hy)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    monotone_nat_of_le_succ he (Nat.zero_le n))

theorem exists_steady (ht : 0 ≤ t) : ∃ x, W.Steady M ht x := by
  let x : M.Domain := ⟨M.blind,M.blind_prior⟩
  obtain ⟨y,hy,_⟩ := W.orbit_fixed M ht x (Or.inl (M.blind_le (W.operator M ht x).property))
  exact ⟨y,hy⟩

theorem compact_steady (ht : 0 ≤ t) : IsCompact {x | W.Steady M ht x} :=
  (isClosed_eq (W.operator_cont M ht) continuous_id).isCompact

theorem max_steady (ht : 0 ≤ t) :
    ∃ x, W.Steady M ht x ∧ ∀ y, W.Steady M ht y →
      W.potential M t y.val ≤ W.potential M t x.val := by
  obtain ⟨x,hx,h⟩ := (W.compact_steady M ht).exists_isMaxOn (W.exists_steady M ht)
    ((W.potential_cont M ht).comp continuous_subtype_val).continuousOn
  exact ⟨x,hx,fun y hy => h hy⟩

end Side
end Visibility

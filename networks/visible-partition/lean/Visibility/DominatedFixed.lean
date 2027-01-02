module
public import Visibility.Merge

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {s t : ℝ}

theorem lower_below (hs : 0 < s) {b : M.Domain} (hb : M.Fixed s b.val)
    (hst : s < t) {a : M.Domain} (ha : M.Maximizes t a.val) (w : ℕ) :
    (lower hs.le b hb).tail w ≤ a := by
  have ht := hs.trans hst
  let r : Portion := ⟨s/t,(div_pos hs ht).le,(div_le_one ht).mpr hst.le⟩
  have hr : r.val < 1 := (div_lt_one ht).mpr hst
  rw [← upper_tail ht ha hr w]
  exact (lower hs.le b hb).compare w (upper ht.le a ha r) (M.bot_le _) (M.le_full _)
    (fun x => M.mixed_order x a r hs.le ht.le hst.le (mul_div_cancel₀ _ ht.ne'))

end Spatial

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {s t : ℝ}

def BelowLater (s : ℝ) (x : M.Domain) :=
  ∀ t, s < t → ∀ a : M.Domain, M.Maximizes t a.val → x ≤ a

/-- An arbitrary fixed point can be lowered without decreasing its potential,
so as to lie below all maximizing points at every strictly larger density. -/
theorem dominated_fixed (hs : 0 < s) {b : M.Domain} (hb : M.Fixed s b.val) :
    ∃ x : M.Domain, M.Fixed s x.val ∧ x ≤ b ∧
      M.potential s b.val ≤ M.potential s x.val ∧ M.BelowLater s x := by
  let C := Spatial.lower hs.le b hb
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let x := (U.map C.tail).lim
  have hx : Tendsto C.tail (U : Filter ℕ) (𝓝 x) := (U.map C.tail).le_nhds_lim
  refine ⟨x,?_, le_of_tendsto hx (Eventually.of_forall fun w => (C.tail_bounds w).2),?_,?_⟩
  · exact (M.fixed_compact hs.le).isClosed.mem_of_tendsto
      (continuous_subtype_val.continuousAt.tendsto.comp hx)
      (Eventually.of_forall (Spatial.lower_fixed hs.le hb))
  · have hu : Tendsto (fun w : ℕ => 2*(w:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
        tendsto_natCast_atTop_atTop
    have hu' := (hu.const_div_atTop (s*M.spread)).mono_left
      (show (U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    have hl : Tendsto (fun w => M.potential s (C.tail w).val) (U : Filter ℕ)
        (𝓝 (M.potential s x.val)) :=
      (M.potential_cont hs.le).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hx)
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := M.potential s b.val)).sub hl) hu'
      (Eventually.of_forall (Spatial.lower_cost hs.le hb)))
  · exact fun t hst a ha => le_of_tendsto hx
      (Eventually.of_forall fun w => Spatial.lower_below hs hb hst ha w)

theorem positive_candidate (hs : 0 < s) :
    ∃ x : M.Domain, M.Maximizes s x.val ∧ M.BelowLater s x := by
  obtain ⟨μ,hμ⟩ := M.attained hs.le
  obtain ⟨x,hx,_,he,hl⟩ := M.dominated_fixed hs (b := ⟨μ,hμ.1.1⟩) hμ.1
  exact ⟨x,⟨hx,le_antisymm (M.fixed_le hs.le hx) (hμ.2.symm.le.trans he)⟩,hl⟩

def candidate (s : ℝ) : M.Domain :=
  if h : 0 < s then (M.positive_candidate h).choose else M.bottom

theorem candidate_spec (hs : 0 < s) :
    M.Maximizes s (M.candidate s).val ∧ M.BelowLater s (M.candidate s) := by
  rw [candidate,dite_eq_left hs]
  exact (M.positive_candidate hs).choose_spec

theorem candidate_mono (hs : 0 < s) (hst : s < t) :
    M.candidate s ≤ M.candidate t :=
  (M.candidate_spec hs).2 _ hst _ (M.candidate_spec (hs.trans hst)).1

theorem ordered_ascent (ht : 0 ≤ t) {x : M.Domain} (hx : x ≤ M.iterateBP ht x) :
    ∃ y : M.Domain, M.Fixed t y.val ∧ x ≤ y ∧ M.potential t x.val ≤ M.potential t y.val := by
  let a := fun n : ℕ => (M.iterateBP ht)^[n] x
  have hs (n : ℕ) : a (n+1) = M.iterateBP ht (a n) := Function.iterate_succ_apply' _ _ _
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [hs (n+1)]
      exact (hs n).le.trans (M.bp_increasing ht ih)
  obtain ⟨y,hy,h⟩ := compact_increasing ha
  refine ⟨y,(M.iter_eq_iff ht _).mp ?_,h 0,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq ((M.bp_continuous ht).continuousAt.tendsto.comp hy)
      (hy.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun n => (hs n).symm)
  · have hc : Monotone (fun n => M.potential t (a n).val) := by
      apply monotone_nat_of_le_succ
      intro n
      have h' := ha (Nat.le_succ n)
      rw [hs] at h' ⊢
      exact M.ascent ht (a n).property (.inl h')
    have hlim := (M.potential_cont ht).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hy)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => hc (Nat.zero_le n))

end SBM
end Visibility

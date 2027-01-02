module
public import Visibility.CanonicalPartitions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Spatial
open scoped SBM
variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

/-- The half line with boundary law `b`, when a share of every input is held at `a`. -/
def heldLower (ht : 0 ≤ t) (r : Portion) (a b : M.Domain)
    (hb : M.iterateBP ht (M.blend r a b) = b) : Chain M where
  low := M.bottom
  seed := b
  T := M.iterateBP ht ∘ M.blend r a
  mono := (M.bp_increasing ht).comp (M.blend_mono r a)
  cont := (M.bp_continuous ht).comp (M.blend_cont r a)
  init := M.bot_le _
  sub := M.bot_le _
  sup := hb.le

namespace Chain
variable (C : Chain M) (w : ℕ)

theorem held_shift (ht : 0 ≤ t) (r : Portion) (a : M.Domain)
    (hc : C.T = M.iterateBP ht ∘ M.blend r a) (z : ℤ) :
    (2*w+1:ℝ) * (M.psi t (M.blend r a (smooth M w (C.profile w) z)).val -
      M.psi t (M.blend r a (smooth M w (C.profile w) (z+1))).val) ≤
    t * r.val * (C.flux w z - C.flux w (z+1)) := by
  let x := smooth M w (C.profile w)
  have ho : x (z+1) ≤ x z := smooth_anti M w (C.profile_anti w) (by omega : z ≤ z+1)
  have hb : M.iterateBP ht (M.blend r a (x z)) ≤ C.profile w z := by
    rw [show M.iterateBP ht (M.blend r a (x z)) = C.T (x z) by rw [hc]; rfl]
    rcases le_or_gt z 0 with h | h
    · rw [C.boundary w h]
      have he := smooth_mono M w (show C.profile w ≤ fun _ => C.seed from C.below_seed w) z
      rw [smooth_const] at he
      exact (C.mono he).trans C.sup
    · exact (C.inside w h).le
  have hs := M.psi_support ht (M.blend r a (x z)).property (M.blend r a (x (z+1))).property
    (.inr (M.blend_mono r a ho))
  change t * (M.pair (M.iterateBP ht (M.blend r a (x z))) (M.blend r a (x (z+1))) -
    M.pair (M.iterateBP ht (M.blend r a (x z))) (M.blend r a (x z))) ≤ _ at hs
  rw [M.pair_blend,M.pair_blend] at hs
  have htr : 0 ≤ t*r.val := mul_nonneg ht r.property.1
  have hm := mul_le_mul_of_nonneg_left (M.pair_mixed hb ho) htr
  have h₁ : M.psi t (M.blend r a (x z)).val - M.psi t (M.blend r a (x (z+1))).val ≤
      t*r.val * (M.pair (C.profile w z) (x z) - M.pair (C.profile w z) (x (z+1))) := by
    linarith
  unfold x at h₁
  rw [pair_smooth,pair_smooth,← sub_div,block_shift,← mul_div_assoc] at h₁
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : 0 < (2*w+1:ℝ))).mp h₁).trans
    (mul_le_mul_of_nonneg_left (C.flux_diff w z) htr)

theorem held_cost (ht : 0 ≤ t) (r : Portion) (a : M.Domain)
    (hc : C.T = M.iterateBP ht ∘ M.blend r a) :
    (M.psi t (M.blend r a C.seed).val - t*r.val*M.pair C.seed C.seed/2) -
      (M.psi t (M.blend r a (C.tail w)).val - t*r.val*M.pair (C.tail w) (C.tail w)/2) ≤
      t*r.val*M.spread / (2*w+1:ℝ) := by
  let D := fun z => (2*w+1:ℝ) * M.psi t (M.blend r a (smooth M w (C.profile w) z)).val -
    t*r.val*C.flux w z
  have htr : 0 ≤ t*r.val := mul_nonneg ht r.property.1
  have hm (z : ℤ) : D z ≤ D (z+1) := by
    unfold D
    linarith [C.held_shift w ht r a hc z]
  have h (k : ℕ) : D (-(w:ℤ)) ≤ D (-(w:ℤ) + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ih.trans (hm _)
  have hu := (M.psi_continuous ht).continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp
      ((M.blend_cont r a).continuousAt.tendsto.comp (smooth_lim M w (C.tail_limit w))))
  have hl : Tendsto D atTop
      (𝓝 ((2*w+1:ℝ)*M.psi t (M.blend r a (C.tail w)).val -
        t*r.val*((w:ℝ)*M.pair (C.tail w) (C.tail w) + M.pair C.seed (C.tail w)))) :=
    (hu.const_mul _).sub ((C.flux_end w).const_mul _)
  have he := ge_of_tendsto (hl.comp (tendsto_atTop_add_const_left _ (-(w:ℤ))
    (tendsto_natCast_atTop_atTop (R := ℤ)))) (Eventually.of_forall h)
  have ha : M.pair C.seed C.seed/2 + M.pair (C.tail w) (C.tail w)/2 -
      M.pair C.seed (C.tail w) ≤ M.spread := by
    unfold SBM.spread
    linarith [M.pair_upper C.seed C.seed,M.pair_upper (C.tail w) (C.tail w),
      M.pair_lower C.seed (C.tail w)]
  unfold D at he
  rw [C.flux_start,C.smooth_seed] at he
  have ha' := mul_le_mul_of_nonneg_left ha htr
  rw [le_div_iff₀ (by positivity : (0:ℝ)<2*w+1)]
  linarith

end Chain
end Spatial

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- The potential when a share `1-r` of the messages has the fixed law `a`. -/
def heldValue (t : ℝ) (r : Portion) (a b : M.Domain) :=
  M.psi t (M.blend r a b).val - t*r.val*M.pair b b/2

theorem blend_below (r : Portion) {a c : M.Domain} (h : c ≤ a) :
    c ≤ M.blend r a c ∧ M.blend r a c ≤ a := by
  refine ⟨?_,(M.blend_mono r a h).trans (M.blend_self r a).le⟩
  apply (M.pool_const (binary r) c).symm.le.trans
  apply M.pool_mono
  intro i
  cases i
  · exact h
  · exact le_rfl

theorem held_cont (ht : 0 ≤ t) (r : Portion) (a : M.Domain) :
    Continuous (M.heldValue t r a) := by
  have h₁ := (M.psi_continuous ht).comp (continuous_subtype_val.comp (M.blend_cont r a))
  have h₂ := M.pair_cont.comp (continuous_id.prodMk continuous_id)
  exact h₁.sub ((continuous_const.mul h₂).div_const 2)

theorem held_below (ht : 0 < t) {a c : M.Domain} (ha : M.Maximizes t a.val)
    (r : Portion) (hr : r.val < 1) (h : c ≤ a)
    (hc : M.iterateBP ht.le (M.blend r a c) = c)
    (hp : M.heldValue t r a a ≤ M.heldValue t r a c) : c = a := by
  let x := M.blend r a c
  have hx : c ≤ x ∧ x ≤ a := M.blend_below r h
  have he : M.updateLaw ht.le x.property = c.val := congrArg Subtype.val hc
  have hu : M.updateLaw ht.le a.property = a.val :=
    congrArg Subtype.val ((M.iter_eq_iff ht.le a).mpr ha.1)
  have hf := M.ordered_bound ht.le x.property (.inr (by rw [he]; exact hx.1))
  have ha' := ha.2
  unfold heldValue at hp
  rw [M.blend_self] at hp
  have hxx : M.pair x x = (1-r.val)*((1-r.val)*M.pair a a+r.val*M.pair a c) +
      r.val*((1-r.val)*M.pair a c+r.val*M.pair c c) := by
    rw [show M.pair x x = M.pair x (M.blend r a c) from rfl,M.pair_blend,
      M.pair_comm x a,M.pair_comm x c,show x = M.blend r a c from rfl,
      M.pair_blend,M.pair_blend,M.pair_comm c a]
  have hq := M.polarize h h
  change M.pair c a - M.pair c c ≤ M.pair a a - M.pair a c at hq
  rw [M.pair_comm c a] at hq
  simp only [potential,H_coupling] at hf ha'
  change M.psi t x.val - t*(M.pair x x/2) ≤ _ at hf
  change M.psi t a.val - t*(M.pair a a/2) = _ at ha'
  have hz : r.val*(M.pair a a + M.pair c c - 2*M.pair a c) = 0 := by
    apply le_antisymm _ (mul_nonneg r.property.1 (by linarith))
    have hm : t*(1-r.val)*(r.val*(M.pair a a + M.pair c c - 2*M.pair a c)) ≤ 0 := by
      rw [hxx] at hf
      change M.psi t a.val - t*r.val*M.pair a a/2 ≤ M.psi t x.val - t*r.val*M.pair c c/2 at hp
      nlinarith [hp,hf,ha']
    exact nonpos_of_mul_nonpos_right hm (mul_pos ht (sub_pos.mpr hr))
  have hg := M.square_gram ht x.property a.property hx.2 (by
    rw [hu,he]
    change M.pair a a - M.pair a x = M.pair c a - M.pair c x
    rw [show x = M.blend r a c from rfl,M.pair_blend,M.pair_blend,M.pair_comm c a]
    linarith)
  exact Subtype.ext (he.symm.trans ((M.update_equal ht x.property a.property hx.2 hg).trans hu))

/-- With a positive share of the messages held at a maximizing law, that law
is the only steady law of at least the same value. No order is assumed. -/
theorem held_unique (ht : 0 < t) {a b : M.Domain} (ha : M.Maximizes t a.val)
    (r : Portion) (hr : r.val < 1) (hb : M.iterateBP ht.le (M.blend r a b) = b)
    (hp : M.heldValue t r a a ≤ M.heldValue t r a b) : a = b := by
  let C := Spatial.heldLower ht.le r a b hb
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let c := (U.map C.tail).lim
  have hc : Tendsto C.tail (U : Filter ℕ) (𝓝 c) := (U.map C.tail).le_nhds_lim
  have hca : c ≤ a := le_of_tendsto hc (Eventually.of_forall fun w => by
    rw [← Spatial.upper_tail ht ha hr w]
    exact C.compare w (Spatial.upper ht.le a ha r) (M.bot_le _) (M.le_full _) (fun _ => le_rfl))
  have hcb : c ≤ b := le_of_tendsto hc (Eventually.of_forall fun w => (C.tail_bounds w).2)
  have hf : M.iterateBP ht.le (M.blend r a c) = c := by
    have h := C.cont.continuousAt.tendsto.comp hc
    exact tendsto_nhds_unique h (hc.congr fun w => (C.tail_fixed w).symm)
  have hv : M.heldValue t r a b ≤ M.heldValue t r a c := by
    have hu : Tendsto (fun w : ℕ => 2*(w:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
        tendsto_natCast_atTop_atTop
    have hu' := (hu.const_div_atTop (t*r.val*M.spread)).mono_left
      (show (U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    have hl := (M.held_cont ht.le r a).continuousAt.tendsto.comp hc
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := M.heldValue t r a b)).sub hl) hu'
      (Eventually.of_forall fun w => C.held_cost w ht.le r a rfl))
  have he : c = a := M.held_below ht ha r hr hca hf (hp.trans hv)
  apply M.anchored_max ht ha r hr (he ▸ hcb) hb
  unfold heldValue at hp
  rwa [M.blend_self] at hp

theorem held_max (ht : 0 < t) {a b : M.Domain} (ha : M.Maximizes t a.val)
    (r : Portion) (hr : r.val < 1) (hb : M.iterateBP ht.le (M.blend r a b) = b) :
    M.heldValue t r a b ≤ M.heldValue t r a a := by
  rcases le_total (M.heldValue t r a b) (M.heldValue t r a a) with h | h
  · exact h
  · rw [M.held_unique ht ha r hr hb h]

end SBM
end Visibility

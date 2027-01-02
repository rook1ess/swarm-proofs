module

public import Astra.BoundaryChange

@[expose] public section
noncomputable section
namespace Astra.Chain
open Finset Filter Topology

theorem sum_limit (n : ℕ) {f : ℤ → ℝ} {u : ℝ} (h : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun i => ∑ j ∈ window n i, f j) atTop (𝓝 (spanSize n * u)) := by
  have he (i : ℤ) : (∑ j ∈ window n i, f j) = ∑ j ∈ window n 0, f (j+i) := by
    have e := avg_shift n f 0 i
    rw [zero_add,avg,avg] at e
    exact (div_left_inj₀ (size_pos n).ne').mp e
  simp only [he]
  have hi (j : ℤ) (_ : j ∈ window n 0) :
      Tendsto (fun i => f (j+i)) atTop (𝓝 u) :=
    h.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  simpa only [sum_const,nsmul_eq_mul,window_card] using tendsto_finsetSum _ hi

theorem vanish_size {x B : ℝ} (h : ∀ n : ℕ, spanSize n * x ≤ B) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_nat_gt (B/x)
  have hh : B/x < spanSize n := hn.trans (by unfold spanSize; linarith [(Nat.cast_nonneg (α := ℝ) n)])
  exact (h n).not_gt ((div_lt_iff₀ hx).mp hh)

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (S : Sym L)
  {t : ℝ} (E : Engine S t) (w : ℕ)

theorem ledger_bound (a b : ℤ) (x : Profile L) :
    let I := Icc a b
    ∑ i ∈ I, A S E w x i ≤ ledger S E w I x ∧
    ledger S E w I x ≤ ∑ i ∈ I, A S E w x i + t/2 * (2*w * cc S (full L) (full L)) := by
  intro I
  unfold ledger
  rw [sum_add_distrib,← mul_sum]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by have := E.nonneg; positivity) (sum_nonneg fun i _ =>
      mul_nonneg (fringe_mem _ _ _).1 (height_bound S x i).1))
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by have := E.nonneg; positivity)) _
  have h := mul_le_mul_of_nonneg_right (fringe_bound w a b) (show 0 ≤ cc S (full L) (full L)
    from S.coupling_nonneg _ _)
  rw [sum_mul] at h
  exact le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (height_bound S x i).2 (fringe_mem _ _ _).1) h

theorem far_mono {b c u v : Balanced L} (h : Refines b.val c.val)
    (hu : Tendsto (profile S E w b) atTop (𝓝 u))
    (hv : Tendsto (profile S E w c) atTop (𝓝 v)) :
    E.potential u ≤ E.potential v := by
  let B := t/2 * (2*w * cc S (full L) (full L))
  apply sub_nonpos.mp
  refine vanish_size (B := B) ?_
  intro n
  rw [mul_sub,sub_le_iff_le_add']
  refine le_of_tendsto_of_tendsto (sum_limit n (A_limit S E w hu))
    ((sum_limit n (A_limit S E w hv)).add tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop (n:ℤ)] with i hi
  have hI : ∀ j ∈ window n i, 0 < j := by
    intro j hj; simp only [window,mem_Icc] at hj; omega
  exact (ledger_bound S E w _ _ _).1.trans
    ((ledger_order S E w (window n i) hI h).trans (ledger_bound S E w _ _ _).2)

theorem symmetric_lower (ht : 0 ≤ t) (w : ℕ) {b : Balanced L} (hb : S.Fixed t b.val) :
    ∃ v : Balanced L, Invariant v.val ∧ S.Fixed t v.val ∧
      S.Φ t b.val - S.Φ t v.val ≤ t/2 * (cc S (full L) (full L)/spanSize w) := by
  have h : Allowed S (S.rawEngine ht) b := by
    change Refines (S.iterateBP ht b).val b.val
    rw [(S.iter_eq_iff ht b).mpr hb]; exact Refines.refl _
  obtain ⟨u,hu,_⟩ := end_fixed S (S.rawEngine ht) w h
  obtain ⟨v,hv,hf⟩ := end_fixed S (S.rawEngine ht) w (full_allowed S (S.rawEngine ht))
  have hi : Invariant v.val := invariant_limit (continuous_subtype_val.continuousAt.tendsto.comp hv)
    (profile_inv S (S.rawEngine ht) w (b := full L) (S.raw_preserves ht) invariant_reveal)
  have hm := far_mono S (S.rawEngine ht) w (b := b) (c := full L) (refines_reveal b.property) hu hv
  exact ⟨v,hi,(S.iter_eq_iff ht _).mp hf,(sub_le_sub_left hm _).trans (translate S (S.rawEngine ht) w h hu)⟩

end Astra.Chain

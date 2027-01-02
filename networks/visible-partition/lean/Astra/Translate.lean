module

public import Astra.Flux

@[expose] public section
noncomputable section
namespace Astra.Chain
open Finset Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (S : Sym L)
  {t : ℝ} (E : Engine S t) (w : ℕ) {x : Profile L}

def shift (x : Profile L) : Profile L := fun i => x (i-1)

omit [DecidableEq L] [Nonempty L] in
theorem shift_inc (h : Decr x) : Le x (shift x) :=
  fun i => h (i-1) i (by omega)

omit [DecidableEq L] [Nonempty L] in
theorem shift_mean (x : Profile L) (i : ℤ) : mean w (shift x) i = mean w x (i-1) := by
  unfold shift; simp only [sub_eq_add_neg,mean_shift]

theorem shift_step (h : Decr x)
    (hbp : ∀ i, Refines (E.T (mean w x i)).val (x i).val) (i : ℤ) :
    A S E w x (i-1) - A S E w x i ≤ t/2 *
      (flux S w x (shift x) i + (height S x (i-1) - height S x i)/spanSize w) := by
  have hh : Refines (E.T (mean w (shift x) i)).val (shift x i).val := by
    rw [shift_mean]; exact hbp (i-1)
  have he : A S E w x (i-1) = A S E w (shift x) i := by
    simp only [A,shift_mean]; rfl
  rw [he]
  refine (A_upper S E w (shift_inc h) hh).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by have := E.nonneg; positivity))
  rw [shift_mean,mean_cc,mean_cc,mean_cc,mean_cc,← avg_sub,← avg_sub]
  change avg w (gap S x (shift x) i) (i-1) - avg w (gap S x (shift x) i) i ≤ _
  rw [avg_step]
  exact div_le_div_of_nonneg_right ((sub_le_self _
    (gap_bound S (shift_inc h) i (i+w)).1).trans (gap_bound S (shift_inc h) i _).2)
    (size_pos w).le

theorem right_cost {a n : ℤ} (r : ℝ) (hr : 0 ≤ r) :
    ∑ i ∈ Icc a n, (if n-w < i then r else 0) ≤ (w : ℝ) * r := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  have h : (Icc a n).filter (fun i => n-w < i) ⊆ Ioc (n-w) n := by
    intro i hi
    simp only [mem_filter,mem_Icc,mem_Ioc] at *; omega
  have hc := card_le_card h
  rw [Int.card_Ioc,show (n-(n-w)).toNat = w by omega] at hc
  exact_mod_cast hc

theorem shift_flux (h : Decr x) (hb : ∀ i ≤ 0, x i = x 0) (n : ℤ) :
    ∑ i ∈ Icc (-(w : ℤ)) n, flux S w x (shift x) i ≤
      w * (height S x n - height S x (n+w)) := by
  have hr := sub_nonneg.mpr (height_anti S h (show n ≤ n+w by omega))
  refine le_trans ?_ (right_cost w (a := -(w : ℤ)) (n := n) _ hr)
  refine exterior_le _ w _ (flow_swap S x (shift x)) _
    (fun i _ => by split; exact hr; exact le_rfl) ?_
  intro i hi j hj hout
  refine (flow_le S (shift_inc h) i j).trans ?_
  change height S x (j-1) - height S x j ≤ _
  simp only [window,mem_Icc] at hi hj hout
  by_cases hj' : j ≤ 0
  · have hz : height S x (j-1) = height S x j := by
      unfold height; rw [hb (j-1) (by omega),hb j hj']
    rw [hz,sub_self]; split; exact hr; exact le_rfl
  rw [ite_eq_left (by omega)]
  exact sub_le_sub (height_anti S h (by omega)) (height_anti S h (by omega))

theorem shift_sum (h : Decr x) (hb : ∀ i ≤ 0, x i = x 0)
    (hbp : ∀ i, Refines (E.T (mean w x i)).val (x i).val)
    (n : ℤ) (hn : 0 ≤ n) :
    A S E w x (-↑w-1) - A S E w x n ≤ t/2 *
      (w * (height S x n - height S x (n+w)) + cc S (full L) (full L)/spanSize w) := by
  let a := -(w : ℤ)
  have ha : a ≤ n := by unfold a; omega
  have hs := sum_le_sum (s := Icc a n) (fun i _ => shift_step S E w h hbp i)
  rw [step_sum _ _ _ ha,← mul_sum,sum_add_distrib,← sum_div,step_sum _ _ _ ha] at hs
  have hc := (sub_le_self (height S x (a-1)) (height_bound S x n).1).trans
    (height_bound S x (a-1)).2
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add (shift_flux S w h hb n)
    (div_le_div_of_nonneg_right hc (size_pos w).le)) (by have := E.nonneg; positivity))

theorem height_limit {b : Balanced L} (h : Tendsto x atTop (𝓝 b)) :
    Tendsto (height S x) atTop (𝓝 (cc S b (full L))) :=
  (cc_cont S).continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)

theorem translate {b u : Balanced L} (hb : Allowed S E b)
    (hu : Tendsto (profile S E w b) atTop (𝓝 u)) :
    E.potential b - E.potential u ≤ t/2 * (cc S (full L) (full L)/spanSize w) := by
  let x := profile S E w b
  have hx (i : ℤ) (hi : i ≤ 0) : x i = b := boundary S E w b hi
  have hA : A S E w x (-↑w-1) = E.potential b := by
    have hm : mean w x (-↑w-1) = b := mean_const_on w fun j hj =>
      hx j (by simp only [window,mem_Icc] at hj; omega)
    rw [A,hm,hx _ (by omega)]; rfl
  have he := height_limit S hu
  have he' : Tendsto (fun n : ℤ => height S x (n+w)) atTop (𝓝 (cc S u (full L))) :=
    he.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hright := (tendsto_const_nhds (x := t/2)).mul
    (((tendsto_const_nhds (x := (w:ℝ))).mul (he.sub he')).add
      (tendsto_const_nhds (x := cc S (full L) (full L)/spanSize w)))
  simp only [sub_self,mul_zero,zero_add] at hright
  rw [← hA]
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (A_limit S E w hu)) hright
    ((eventually_ge_atTop (0:ℤ)).mono fun n hn =>
      shift_sum S E w (profile_decr S E w hb) (fun i hi => (hx i hi).trans (hx 0 le_rfl).symm)
        (super_profile S E w hb) n hn)

end Astra.Chain

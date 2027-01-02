module

public import Astra.Translate

@[expose] public section
noncomputable section
namespace Astra.Chain
open Finset Filter Topology

def fringe (w : ℕ) (I : Finset ℤ) (i : ℤ) : ℝ :=
  if window w i ⊆ I then 0 else 1

theorem fringe_mem (w : ℕ) (I : Finset ℤ) (i : ℤ) :
    0 ≤ fringe w I i ∧ fringe w I i ≤ 1 := by
  unfold fringe; split <;> norm_num

theorem fringe_bound (w : ℕ) (a b : ℤ) :
    ∑ i ∈ Icc a b, fringe w (Icc a b) i ≤ 2 * w := by
  have h : ∑ i ∈ Icc a b, (if i < a+w then (1:ℝ) else 0) ≤ w := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hh : (Icc a b).filter (fun i => i < a+w) ⊆ Ico a (a+w) := by
      intro i hi; simp only [mem_filter,mem_Icc,mem_Ico] at *; omega
    have hc := card_le_card hh
    rw [Int.card_Ico,show (a+w-a).toNat = w by omega] at hc
    exact_mod_cast hc
  have hh := add_le_add h (right_cost w (a := a) (n := b) 1 zero_le_one)
  rw [← sum_add_distrib,mul_one,← two_mul] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro i _
  unfold fringe
  split_ifs with hw hl hr <;> norm_num
  exact (hw (fun j hj => by simp only [window,mem_Icc] at *; omega)).elim

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (S : Sym L)
  {t : ℝ} (E : Engine S t) (w : ℕ)

def ledger (I : Finset ℤ) (x : Profile L) :=
  ∑ i ∈ I, (A S E w x i + t/2 * (fringe w I i * height S x i))

theorem ledger_cont (I : Finset ℤ) : Continuous (ledger S E w I) := by
  apply continuous_finsetSum
  intro i _
  have g : Continuous (fun x : Profile L => (x i,full L)) :=
    (continuous_apply i).prodMk continuous_const
  exact (A_cont S E w i).add (continuous_const.mul (continuous_const.mul
    ((cc_cont S).comp g)))

theorem ledger_mono (I : Finset ℤ) (hI : ∀ i ∈ I, 0 < i) {b : Balanced L} {x : Profile L}
    (h : Le x (advance S E w b x)) :
    ledger S E w I x ≤ ledger S E w I (advance S E w b x) := by
  let y := advance S E w b x
  let r := fun i => fringe w I i * (height S y i - height S x i)
  have hr (i : ℤ) (_ : i ∈ I) : 0 ≤ r i :=
    mul_nonneg (fringe_mem _ _ _).1 (sub_nonneg.mpr (height_mono S h i))
  have he (i j : ℤ) : -flow S x y i j = - -flow S x y j i := congrArg Neg.neg (flow_swap S x y i j)
  have hf : ∑ i ∈ I, -flux S w x y i ≤ ∑ i ∈ I, r i := by
    have kk := exterior_le I w (fun i j => -flow S x y i j) he r hr (by
      intro i _ j hj hj'
      unfold r fringe
      rw [ite_eq_right (fun hs => hj' (hs hj)),one_mul,← flow_swap]
      exact flow_le S h j i)
    simpa only [flux,avg,sum_neg_distrib,neg_div] using kk
  rw [sum_neg_distrib,neg_le_iff_add_nonneg'] at hf
  apply sub_nonneg.mp
  rw [ledger,ledger,← sum_sub_distrib]
  have hs := mul_nonneg (show 0 ≤ t/2 from div_nonneg E.nonneg (by norm_num)) hf
  rw [← sum_add_distrib,mul_sum] at hs
  apply hs.trans
  apply sum_le_sum
  intro i hi
  have hh : E.T (mean w x i) = y i := by simp [y,advance,(hI i hi).not_ge]
  have hg := A_gain S E w h hh
  dsimp [r,y] at *
  linarith

omit [DecidableEq L] in
theorem warm_start {b c : Balanced L} (h : Refines b.val c.val) :
    let p := fun n : ℕ => (advance S E w c)^[n] (profile S E w b)
    (∀ n, Le (p n) (p (n+1))) ∧ Tendsto p atTop (𝓝 (profile S E w c)) := by
  intro p
  have hs (n : ℕ) : p (n+1) = advance S E w c (p n) := Function.iterate_succ_apply' _ _ _
  have hp (n : ℕ) : Le (p n) (p (n+1)) := by
    induction n with
    | zero =>
      have he := advance_mono S E w h (Le.refl (profile S E w b))
      rw [stationary] at he; exact he
    | succ n ih =>
      rw [hs (n+1),hs n]
      rw [hs n] at ih
      exact advance_mono _ _ _ (Refines.refl _) ih
  obtain ⟨z,hz⟩ := limit_inc p hp
  have hfix : advance S E w c z = z := by
    have hh := hz.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,hs] at hh
    exact tendsto_nhds_unique ((advance_cont S E w c).continuousAt.tendsto.comp hz) hh
  have hu : Le (profile S E w c) z :=
    profile_least S E w (by rw [hfix]; exact Le.refl _)
  have hlo (n : ℕ) : Le (p n) (profile S E w c) := by
    induction n with
    | zero => exact profile_mono S E w h
    | succ n ih =>
      have he := advance_mono S E w (Refines.refl c.val) ih
      rw [stationary] at he
      rw [hs]; exact he
  have he : z = profile S E w c := funext fun i => Subtype.ext (Refines.antisymm
    (Refines.limit (tendsto_pi_nhds.mp hz i) tendsto_const_nhds
      (Eventually.of_forall fun n => hlo n i)) (hu i))
  exact ⟨hp,he ▸ hz⟩

theorem ledger_order (I : Finset ℤ) (hI : ∀ i ∈ I, 0 < i)
    {b c : Balanced L} (h : Refines b.val c.val) :
    ledger S E w I (profile S E w b) ≤ ledger S E w I (profile S E w c) := by
  let p := fun n : ℕ => (advance S E w c)^[n] (profile S E w b)
  obtain ⟨hp,hz⟩ := warm_start S E w h
  refine ge_of_tendsto ((ledger_cont S E w I).continuousAt.tendsto.comp hz)
    (Eventually.of_forall ?_)
  intro n
  change ledger S E w I (profile S E w b) ≤ ledger S E w I (p n)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hs : p (n+1) = advance S E w c (p n) := Function.iterate_succ_apply' _ _ _
    have hh : Le (p n) (p (n+1)) := hp n
    rw [hs] at hh ⊢
    exact ih.trans (ledger_mono S E w I hI hh)

end Astra.Chain

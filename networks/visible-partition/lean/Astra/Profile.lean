module

public import Astra.Engine

@[expose] public section
noncomputable section
namespace Astra.Chain
open Filter Topology

variable {L : Type*} [Fintype L]
  (S : Sym L) {t : ℝ} (E : Engine S t) (w : ℕ)

def Allowed (b : Balanced L) := Refines (E.T b).val b.val

def advance (b : Balanced L) (x : Profile L) (i : ℤ) :=
  if i ≤ 0 then b else E.T (mean w x i)

theorem advance_cont (b : Balanced L) : Continuous (advance S E w b) := by
  apply continuous_pi
  intro i
  by_cases h : i ≤ 0
  · simp only [advance,ite_eq_left h]; exact continuous_const
  · simp only [advance,ite_eq_right h]; exact (E.T_cont).comp (mean_cont w i)

theorem advance_mono {b c : Balanced L} {x y : Profile L}
    (h : Refines b.val c.val) (hxy : Le x y) :
    Le (advance S E w b x) (advance S E w c y) := by
  intro i
  unfold advance
  split
  · exact h
  · exact E.mono (mean_mono w hxy i)

theorem advance_top {b : Balanced L} (hb : Allowed S E b) (x : Profile L)
    (hx : Le x (fun _ => b)) : Le (advance S E w b x) (fun _ => b) := by
  intro i
  unfold advance
  split
  · exact Refines.refl _
  · have h := mean_mono w hx i
    rw [mean_const_on w (x := fun _ => b) (fun _ _ => rfl)] at h
    exact (E.mono h).trans hb

theorem advance_decr {b : Balanced L} (hb : Allowed S E b) (x : Profile L)
    (hx : Le x (fun _ => b)) (h : Decr x) : Decr (advance S E w b x) := by
  intro i j hij
  by_cases hi : i ≤ 0
  · rw [show advance S E w b x i = b by simp [advance,hi]]
    exact advance_top S E w hb x hx j
  have hj : ¬j ≤ 0 := by omega
  simp only [advance,ite_eq_right hi,ite_eq_right hj]
  exact E.mono (mean_decr w h _ _ hij)

variable [Nonempty L]
def run (b : Balanced L) (n : ℕ) :=
  (advance S E w b)^[n] (fun _ => (⟨trivialLaw L,trivial_centered⟩ : Balanced L))

theorem run_succ (b : Balanced L) (n : ℕ) :
    run S E w b (n+1) = advance S E w b (run S E w b n) := Function.iterate_succ_apply' _ _ _

theorem run_inc (b : Balanced L) (n : ℕ) :
    Le (run S E w b n) (run S E w b (n+1)) := by
  induction n with
  | zero => exact fun i => Sym.origin_le (run S E w b 1 i).property
  | succ n ih =>
    rw [run_succ _ _ _ _ (n+1),run_succ _ _ _ _ n]
    rw [run_succ _ _ _ _ n] at ih
    exact advance_mono _ _ _ (Refines.refl _) ih

theorem run_bound {b : Balanced L} (hb : Allowed S E b) (n : ℕ) :
    Le (run S E w b n) (fun _ => b) ∧ Decr (run S E w b n) := by
  induction n with
  | zero => exact ⟨fun _ => Sym.origin_le b.property, fun _ _ _ => Refines.refl _⟩
  | succ n ih =>
    rw [run_succ]
    exact ⟨advance_top S E w hb _ ih.1,advance_decr S E w hb _ ih.1 ih.2⟩

theorem run_inv {b : Balanced L} (hi : E.Preserves) (hb : Invariant b.val) (n : ℕ) :
    ∀ i, Invariant (run S E w b n i).val := by
  induction n with
  | zero => exact fun _ => invariant_origin
  | succ n ih =>
    intro i
    rw [run_succ,advance]
    split
    · exact hb
    · exact hi _ (mean_inv w ih i)

def profile (b : Balanced L) : Profile L :=
  (limit_inc _ (run_inc S E w b)).choose

theorem run_limit (b : Balanced L) :
    Tendsto (run S E w b) atTop (𝓝 (profile S E w b)) :=
  (limit_inc _ (run_inc S E w b)).choose_spec

theorem stationary (b : Balanced L) :
    advance S E w b (profile S E w b) = profile S E w b := by
  have hh := run_limit S E w b
  have h' := hh.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,run_succ] at h'
  exact tendsto_nhds_unique ((advance_cont S E w b).continuousAt.tendsto.comp hh) h'

theorem profile_decr {b : Balanced L} (hb : Allowed S E b) :
    Decr (profile S E w b) :=
  decr_limit (fun n => (run_bound S E w hb n).2) (run_limit _ _ _ _)

theorem profile_inv {b : Balanced L} (hi : E.Preserves) (hb : Invariant b.val) (i : ℤ) :
    Invariant (profile S E w b i).val :=
  invariant_limit (continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (run_limit S E w b) i)) (fun n => run_inv S E w hi hb n i)

theorem profile_least {b : Balanced L} {x : Profile L}
    (h : Le (advance S E w b x) x) : Le (profile S E w b) x := by
  have hh (n : ℕ) : Le (run S E w b n) x := by
    induction n with
    | zero => exact fun i => Sym.origin_le (x i).property
    | succ n ih =>
      rw [run_succ]
      exact (advance_mono _ _ _ (Refines.refl _) ih).trans h
  exact fun i => Refines.limit (tendsto_pi_nhds.mp (run_limit _ _ _ _) i) tendsto_const_nhds
    (Eventually.of_forall fun n => hh n i)

theorem profile_mono {b c : Balanced L} (h : Refines b.val c.val) :
    Le (profile S E w b) (profile S E w c) := by
  apply profile_least
  have he := advance_mono S E w h (Le.refl (profile S E w c))
  rw [stationary] at he
  exact he

theorem boundary (b : Balanced L) {i : ℤ} (hi : i ≤ 0) : profile S E w b i = b := by
  have he := congrFun (stationary S E w b) i
  simpa only [advance,ite_eq_left hi] using he.symm

theorem interior (b : Balanced L) {i : ℤ} (hi : 0 < i) :
    E.T (mean w (profile S E w b) i) = profile S E w b i := by
  simpa only [advance,ite_eq_right hi.not_ge] using congrFun (stationary S E w b) i

theorem super_profile {b : Balanced L} (hb : Allowed S E b) (i : ℤ) :
    Refines (E.T (mean w (profile S E w b) i)).val (profile S E w b i).val := by
  by_cases hi : i ≤ 0
  · rw [boundary S E w b hi]
    have hlo : Le (profile S E w b) (fun _ => b) :=
      fun j => Refines.limit (tendsto_pi_nhds.mp (run_limit _ _ _ _) j) tendsto_const_nhds
        (Eventually.of_forall fun n => (run_bound S E w hb n).1 j)
    have h := mean_mono w hlo i
    rw [mean_const_on w (x := fun _ => b) (fun _ _ => rfl)] at h
    exact (E.mono h).trans hb
  · rw [interior _ _ _ b (not_le.mp hi)]
    exact Refines.refl _

theorem end_fixed {b : Balanced L} (hb : Allowed S E b) :
    ∃ u : Balanced L, Tendsto (profile S E w b) atTop (𝓝 u) ∧ E.T u = u := by
  obtain ⟨u,hu⟩ := limit_decr (profile_decr S E w hb)
  refine ⟨u,hu,?_⟩
  have h := (E.T_cont).continuousAt.tendsto.comp (mean_limit w hu)
  exact tendsto_nhds_unique (h.congr' ((eventually_gt_atTop (0:ℤ)).mono
    fun i hi => interior S E w b hi)) hu

end Astra.Chain

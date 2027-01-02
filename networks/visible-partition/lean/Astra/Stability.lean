module

public import Astra.Fluctuation
public import Astra.Concentration

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw Function

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

/-- Observables with oscillation controlled by the log likelihoods.
    This formulation composes without choosing a metric on the outputs. -/
def Controlled (f : Y → ℝ) :=
  ∀ y z c, (∀ x, |Real.log (K.lr x y) - Real.log (K.lr x z)| ≤ c) → |f y - f z| ≤ c

theorem log_controlled : K.Controlled (K.logMix p) := by
  have h (y z c) (hh : ∀ x, |Real.log (K.lr x y) - Real.log (K.lr x z)| ≤ c) :
      K.logMix p y - K.logMix p z ≤ c := by
    have hu : K.mix p y ≤ Real.exp c * K.mix p z := by
      unfold mix; rw [← expect_mul_left]
      apply p.expect_mono
      intro x
      rw [← Real.log_le_log_iff (K.pos x y) (mul_pos (Real.exp_pos _) (K.pos x z)),
        Real.log_mul (Real.exp_pos _).ne' (K.pos x z).ne',Real.log_exp]
      linarith [(abs_le.mp (hh x)).2]
    have hl := Real.log_le_log (K.mix_pos p y) hu
    rw [Real.log_mul (Real.exp_pos _).ne' (K.mix_pos p z).ne',Real.log_exp] at hl
    unfold logMix; linarith
  intro y z c hh
  exact abs_le.mpr ⟨by linarith [h z y c (fun x => by rw [abs_sub_comm]; exact hh x)],h y z c hh⟩

omit [Fintype X] in
theorem ctl_left {f : Y × Z → ℝ} (hf : (K.both R).Controlled f) (z : Z) :
    K.Controlled (fun y => f (y,z)) := by
  intro a b c hh
  apply hf
  intro x
  simp only [both,Real.log_mul (K.pos _ _).ne' (R.pos _ _).ne',add_sub_add_right_eq_sub]
  exact hh x

omit [Fintype X] in
theorem ctl_right {f : Y × Z → ℝ} (hf : (K.both R).Controlled f) (y : Y) :
    R.Controlled (fun z => f (y,z)) := by
  intro a b c hh
  apply hf
  intro x
  simp only [both,Real.log_mul (K.pos _ _).ne' (R.pos _ _).ne',add_sub_add_left_eq_sub]
  exact hh x

omit [Fintype X] in
theorem ctl_mean {f : Y × Z → ℝ} (hf : (K.both R).Controlled f) (q : FiniteLaw Z) :
    K.Controlled (fun y => q.expect fun z => f (y,z)) := by
  intro a b c hh
  rw [← expect_sub]
  exact q.abs_expect_le fun z => K.ctl_left R hf z a b c hh

variable {L : Type*} {n : ℕ} (A : Signal (Labels n L) Y)
  (B : Signal (Labels n L) Z) {v d v' d' : ℝ}

structure Stable (v d : ℝ) : Prop where
  noise : ∀ f, A.Controlled f → ∀ x, (A.send x).covariance f f ≤ v
  truth : ∀ f, A.Controlled f → Osc (fun x => (A.send x).expect f) (fun _ => d)

theorem stable_both (ha : A.Stable v d) (hb : B.Stable v' d') :
    (A.both B).Stable (v+v') (d+d') := by
  constructor
  · intro f hf x
    rw [both_send,variance_bind,add_comm v]
    apply add_le_add
    · exact (expect_mono _ (fun y => hb.noise _ (A.ctl_right B hf y) x)).trans_eq (expect_const _ _)
    · exact ha.noise _ (A.ctl_mean B hf _) x
  intro f hf x i a b
  let u := update x i a
  let w := update x i b
  simp only [both_send,expect_bind]
  refine (abs_sub_le _ ((A.send w).expect (fun y => (B.send u).expect (fun z => f (y,z)))) _).trans
    (add_le_add (ha.truth _ (A.ctl_mean B hf (B.send u)) x i a b) ?_)
  rw [← expect_sub]
  exact abs_expect_le _ fun y => hb.truth _ (A.ctl_right B hf y) x i a b

theorem stable_equiv (e : Y ≃ Z)
    (hq : ∀ y, A.base.weight y = B.base.weight (e y))
    (hl : ∀ x y, A.lr x y = B.lr x (e y)) (ha : A.Stable v d) : B.Stable v d := by
  have he (x) (g : Z → ℝ) : (A.send x).expect (g ∘ e) = (B.send x).expect g := by
    apply Fintype.sum_equiv e
    intro y
    simp only [send,hq,hl,Function.comp_apply]
  have hc (g) (hg : B.Controlled g) : A.Controlled (g ∘ e) := by
    intro y z c hy
    exact hg _ _ _ (fun x => by rw [← hl,← hl]; exact hy x)
  constructor
  · intro f hf x
    have hh := ha.noise _ (hc _ hf) x
    rw [covariance,he x f,show (fun y => (f ∘ e) y * (f ∘ e) y) =
      (fun z => f z * f z) ∘ e from rfl,he] at hh
    exact hh
  · intro f hf
    simpa only [he] using ha.truth _ (hc _ hf)

theorem stable_copies (ha : A.Stable v d) (k : ℕ) :
    (A.copies k).Stable (k*v) (k*d) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    have hs (p : FiniteLaw (Fin 0 → Y)) (f : (Fin 0 → Y) → ℝ) :
        p.expect f = f Fin.elim0 :=
      (p.expect_congr (g := fun _ => f Fin.elim0) (fun i => congrArg f (Subsingleton.elim _ _))).trans
        (p.expect_const _)
    constructor
    · intro f _ x; simp [covariance,hs]
    · intro f _ x i a b; simp [hs]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ v,add_comm _ d]
    apply stable_equiv (A.both (A.copies k)) _ (adjoin Y k) _ _ (A.stable_both _ ha ih)
    · intro y; simp [both,copies,FiniteLaw.bind,pi,adjoin,Fin.prod_univ_succ]
    · intro x y; simp [both,copies,adjoin,Fin.prod_univ_succ]

theorem stable_variance [Fintype L] [Nonempty L] (ha : A.Stable v d) (q : FiniteLaw L) :
    A.variance (pi (fun _ => q)) ≤ v + n*d^2 := by
  classical
  let r : FiniteLaw (Labels n L) := pi fun _ => q
  let f := A.logMix r
  have hf : A.Controlled f := A.log_controlled r
  have he : A.variance r =
      (r.bind A.send).covariance (fun z => f z.2) (fun z => f z.2) := by
    simp only [variance,cost,covariance_centered,expect_bind,output_expect,f,pow_two]
  rw [he,variance_bind]
  apply add_le_add
  · exact (r.expect_mono (ha.noise f hf)).trans_eq (expect_const _ _)
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using variance_coarse (fun _ => q) (ha.truth f hf)

end Astra.Signal

module

public import Astra.NoiseWindow

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Binary Direction

variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq L] [Nontrivial L]
    (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) V)
    {t : ℝ} (s : Small (t/n) S.upper) {v d ε c : ℝ} {T : Finset (Msg L)}

def windowLaw (j : ℕ) := avgBelief (S.model.iid n) (S.data (S.padded B j) s).send

def smoothValue (j m : ℕ) [NeZero m] (t : ℝ) :=
  (uniform (Fin m)).expect (fun i => S.enrich (S.padded B (j+i.val)) t)

def smoothSlope (j m : ℕ) [NeZero m] (t : ℝ) :=
  (uniform (Fin m)).expect (fun i => S.enrichSlope (S.padded B (j+i.val)) t)

include s in
theorem smooth_deriv (j m : ℕ) [NeZero m] :
    HasDerivAt (S.smoothValue B j m) (S.smoothSlope B j m t) t :=
  (uniform (Fin m)).hasDerivAt_expect (f := fun u i => S.enrich (S.padded B (j+i.val)) u)
    (fun _ => S.enrich_deriv _ s)

theorem windowGain_nonneg (j k : ℕ) : 0 ≤ S.gainNoise (S.data (S.padded B j) s) k := by
  rw [S.noise_gain]
  exact sub_nonneg.mpr (S.noise_increasing B s (Nat.le_add_right _ _))

theorem avg_sqrt (j m : ℕ) [NeZero m] :
    (uniform (Fin m)).expect (fun i =>
      Real.sqrt (S.corrCost * S.gainNoise (S.data (S.padded B (j+i.val)) s) 1)) ≤
      Real.sqrt (S.corrCost * (4*S.upper^2 / m)) := by
  refine ((uniform (Fin m)).expect_sqrt_le _
    (fun i => mul_nonneg S.corrCost_pos.le (S.windowGain_nonneg B s (j+i.val) 1))).trans ?_
  rw [expect_mul_left]
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by simpa using S.average_gain B s j 1 m) S.corrCost_pos.le

def smoothedError (n m k J : ℕ) (v d t c ε : ℝ) :=
  (t*fee S.lower S.upper + 2*S.upper^2)/n +
  Real.sqrt (S.corrCost * (4*S.upper^2 / m)) +
  (J/(2*c)*(S.errTerm n k (v+S.graphV n t) (d+S.graphShift t)/k + 2*(k*(4*S.upper^2)/m)) +
    2*c*S.upper^2 + ε)

theorem smooth_local (hc : Tiny L c) (hT : S.ProbeNet ε T) (j m k : ℕ) [NeZero m] [NeZero k]
    (hb : ∀ i : Fin m, (S.padded B (j+i.val)).Stable v d) :
    |S.smoothSlope B j m t - (uniform (Fin m)).expect
      (fun i => S.Hamiltonian (S.windowLaw B s (j+i.val)))| ≤
    S.smoothedError n m k T.card v d t c ε := by
  have he := (uniform (Fin m)).abs_expect_dom
    (fun i => S.local_bound (S.padded B (j+i.val)) s (hb i) hc hT k)
  rw [expect_sub] at he
  refine he.trans ?_
  simp only [probeTax,expect_add,expect_const,expect_mul_left,smoothedError]
  refine add_le_add (add_le_add_right (S.avg_sqrt B s j m) _)
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (S.average_gain B s j k m) (by norm_num)) _)
      ?_) _) _)
  have := hc.pos
  positivity

theorem smooth_error (hb : B.Stable v d) (hc : Tiny L c) (hT : S.ProbeNet ε T)
    (j m k : ℕ) [NeZero m] [NeZero k] :
    |S.smoothSlope B j m t - (uniform (Fin m)).expect
      (fun i => S.Hamiltonian (S.windowLaw B s (j+i.val)))| ≤
    S.smoothedError n m k T.card (v+(j+m : ℕ)*(2*S.width)^2)
      (d+(j+m : ℕ)*(2*S.width/n)) t c ε :=
  S.smooth_local B s hc hT j m k (fun i => S.pad_stable B hb (Nat.add_le_add_left i.isLt.le j))

end Astra.Sym

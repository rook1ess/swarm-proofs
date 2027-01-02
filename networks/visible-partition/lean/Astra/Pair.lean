module

public import Astra.GraphGrowth

@[expose] public section
noncomputable section
namespace Astra.Comp
open Supply FiniteLaw MeasureTheory

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
  {S : Sym L} {n m : ℕ} [NeZero n] [NeZero m]

structure State (S : Sym L) (n : ℕ) [NeZero n] where
  Y : Type
  [finiteY : Fintype Y]
  supply : Supply L
  signal : @Signal (Labels n L) Y finiteY
  valid : Matches S supply signal

attribute [instance] State.finiteY

def start (S : Sym L) (n : ℕ) [NeZero n] : State S n :=
  ⟨Unit,blank,Signal.empty _,Matches.empty⟩

namespace State
variable (x : State S n)
def mass := x.supply.mass
omit [DecidableEq L] in
theorem mass_pos : 0 ≤ x.mass := x.supply.nonneg

def add {Z : Type} [Fintype Z] (D : Direction L Z) : State S n :=
  ⟨x.Y × (Fin n × Z),x.supply.addDir n ⟨D.law,D.law_centered⟩,
    x.signal.both (D.mark S n),x.valid.add D⟩

theorem add_mass {Z : Type} [Fintype Z] (D : Direction L Z) :
    (x.add D).mass = x.mass + unitRate n := rfl

end State

inductive Side where
  | graph
  | field

namespace Side
def flip : Side → Side
  | graph => field
  | field => graph

def raw (a : Side) (x : State S n) (t : ℝ) (j : ℕ) :=
  match a with
  | graph => S.enrich (S.padded x.signal j) t
  | field => S.analytic n x.supply t j

def smooth (a : Side) (m : ℕ) [NeZero m] (x : State S n) (t : ℝ) (j : ℕ) :=
  meanSeq m (a.raw x t) j

variable (a : Side) (x : State S n) {t T : ℝ}

theorem raw_cont (hr : S.regular n T) (j : ℕ) :
    ContinuousOn (fun t => a.raw x t j) (Set.Icc 0 T) := by
  cases a
  · exact S.enrich_cont hr _
  · exact S.free_cont _ _

theorem smooth_cont (hr : S.regular n T) (j : ℕ) :
    ContinuousOn (fun t => a.smooth m x t j) (Set.Icc 0 T) := by
  unfold smooth meanSeq expect
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul (a.raw_cont x hr _)

theorem increments (ht : 0 ≤ t) (hr : S.regular n t) :
    BoundedSteps (fun j => n*a.raw x t j) S.markBound := by
  cases a
  · exact S.scaled_steps _ ht hr
  · exact S.analytic_steps _ _ ht

theorem smooth_scaled (t : ℝ) :
    (fun j => n*a.smooth m x t j) = meanSeq m (fun j => n*a.raw x t j) := by
  ext j
  simp only [smooth,meanSeq,expect_mul_left]

theorem raw_init (j : ℕ) :
    |a.raw x 0 j - a.flip.raw x 0 j| ≤ (x.mass + j*unitRate n)*unitRate n*S.markBound := by
  cases a
  · exact x.valid.zero_diff j
  rw [abs_sub_comm]
  exact x.valid.zero_diff j

theorem raw_lip (ht : 0 ≤ t) (hr : S.regular n t) (j : ℕ) :
    |a.raw x t j - a.raw x 0 j| ≤ t*(2*S.markBound) := by
  cases a
  · exact S.growth _ ht hr
  have he := S.free_lip (x.supply.noise n j) ht le_rfl
  rw [sub_zero,abs_of_nonneg ht,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [S.markBound_pos]) ht)

theorem smooth_gap (ht : 0 ≤ t) (hr : S.regular n t) (j : ℕ) :
    a.smooth m x t j - a.raw x t j ∈ Set.Icc 0 (m*S.markBound/n) := by
  have h := (a.increments x ht hr).smooth_gap (m := m) j
  rw [← a.smooth_scaled,← mul_sub] at h
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨nonneg_of_mul_nonneg_right h.1 hn,(le_div_iff₀ hn).mpr (by rw [mul_comm]; exact h.2)⟩

theorem global_cap (ht : 0 ≤ t) (hr : S.regular n t) (j : ℕ) :
    a.raw x t j - a.flip.smooth m x t j ≤
      (x.mass+j*unitRate n)*unitRate n*S.markBound + 4*t*S.markBound := by
  have h₁ := (abs_le.mp (a.raw_init x j)).2
  have h₂ := (abs_le.mp (a.raw_lip x ht hr j)).2
  have h₃ := (abs_le.mp (a.flip.raw_lip x ht hr j)).1
  linarith [(a.flip.smooth_gap (m := m) x ht hr j).1]

end Side
end Astra.Comp

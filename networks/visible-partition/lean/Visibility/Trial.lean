module
public import Visibility.DetectionNull
public import Visibility.InitialGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open Holdout

/-- Four integers enumerate the experiments. Their values need not be
supplied to the final observer. -/
structure Experiment where
  arity : ℕ
  order : ℕ
  stretch : ℕ
  precision : ℕ
  deriving DecidableEq

namespace Experiment
variable (E : Experiment)

def w := E.stretch + 1
instance : NeZero E.w := ⟨Nat.succ_ne_zero _⟩
theorem width_pos : 0 < E.w := Nat.succ_pos _

def s := (E.w:ℝ)/((E.w:ℝ)+2)
def u := ((E.w:ℝ)+1)/((E.w:ℝ)+2)
def τ := tolerance E.precision
def claim := E.order+1

theorem s_pos : 0 < E.s := div_pos (Nat.cast_pos.mpr E.width_pos) (by positivity)
theorem u_pos : 0 < E.u := div_pos (by positivity) (by positivity)
theorem τ_pos : 0 < E.τ := tolerance_pos _
theorem s_lt : E.s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
theorem u_lt : E.u < 1 := (div_lt_one (by positivity)).mpr (by linarith)

def size (m : ℕ) := E.w*m+m+m

theorem size_eq (m : ℕ) : E.size m = (E.w+2)*m := by unfold size; ring

theorem training_rate (k m : ℕ) (hm : 0 < m) (hk : k = E.w*m) :
    E.u/(↑(k+m:ℕ):ℝ) = E.s/k := by
  subst k
  have hw := E.width_pos
  simp only [s,u,Nat.cast_add,Nat.cast_mul]
  rw [← add_one_mul]
  field_simp

theorem test_rate (m : ℕ) (hm : 0 < m) :
    1/(↑(E.w*m+m+m:ℕ):ℝ) = E.u/(↑(E.w*m+m:ℕ):ℝ) := by
  simp only [u,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

def batch (n : ℕ) := n/(E.w+2)

theorem batch_large : Tendsto E.batch atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [eventually_ge_atTop (N*(E.w+2))] with n hn
  exact (Nat.le_div_iff_mul_le (by omega : 0 < E.w+2)).mpr hn

theorem fits (n : ℕ) : E.size (E.batch n) ≤ n := by
  rw [size_eq,batch]
  exact Nat.mul_div_le _ _

theorem slack (n : ℕ) : n ≤ E.size (E.batch n) + (E.w+2) := by
  rw [size_eq,batch]
  have h := Nat.mod_add_div n (E.w+2)
  have h' := Nat.mod_lt n (by omega : 0 < E.w+2)
  omega

theorem size_large : Tendsto (fun n => E.size (E.batch n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [E.batch_large.eventually (eventually_ge_atTop N)] with n hn
  exact hn.trans (Nat.le_add_left _ _)

def checkBlock (m : ℕ) [NeZero m] (g : Graph (E.size m)) :=
  accepts (k := E.w*m) (m := m) (Fin E.arity) E.order E.τ (views (E.w*m+m) m g).1

def test (n : ℕ) (g : Graph n) : Prop :=
  if h : 0 < E.batch n then
    have : NeZero (E.batch n) := ⟨h.ne'⟩
    E.checkBlock (E.batch n) (prefixGraph (E.fits n) g)
  else False

theorem test_eq {n : ℕ} (h : 0 < E.batch n) [NeZero (E.batch n)] (g : Graph n) :
    E.test n g ↔ E.checkBlock (E.batch n) (prefixGraph (E.fits n) g) := by
  rw [test,dite_eq_left h]

end Experiment
end Net

namespace SBM
open Holdout Net
variable {L : Type*} [Fintype L] (M : SBM L) (E : Experiment) {m : ℕ} [NeZero m]

theorem block_result :
    prob (M.law (E.size m) 1) (E.checkBlock m) =
      prob (M.splitLaw E.s (E.w*m) m) (result (Fin E.arity) E.order E.τ) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := M.prefix_prob (Nat.le_add_right (E.w*m+m) m) (E.test_rate m hm)
    (accepts (k := E.w*m) (m := m) (Fin E.arity) E.order E.τ)
  exact h.trans (M.accepts_prob _ _ _ (E.training_rate _ m hm rfl))

end SBM
end Visibility

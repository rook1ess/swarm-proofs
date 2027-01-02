module
public import Visibility.ListTails
public import Visibility.StarPositions

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest Astra.Binary Real
namespace Net
variable {I : Type*} {k m : ℕ} [NeZero m]

def measurements (j : ℕ) (h : Mark (Fin k)) (v : Fans k m) (l : ℕ) :=
  (uniform (Fin m)).expect fun i => pgf h (l * Net.unit j) (v i)

def passes (j : ℕ) (τ : ℝ) (U : I → Mark (Fin k)) (v : Fans k m) :=
  ∃ i, detects j τ (measurements j (U i) v)

open scoped Classical in
def winner (j : ℕ) (τ : ℝ) (U : I → Mark (Fin k)) (v : Fans k m) :=
  if h : passes j τ U v then U (Classical.choose h) else
    (⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩ : Mark (Fin k))

theorem winner_ok {j : ℕ} {τ : ℝ} {U : I → Mark (Fin k)} {v : Fans k m}
    (h : passes j τ U v) : ∃ i, winner j τ U v = U i ∧ detects j τ (measurements j (U i) v) :=
  ⟨Classical.choose h,dite_eq_left h,Classical.choose_spec h⟩

end Net

namespace SBM
open Net
variable {L I : Type*} [Fintype L] (M : SBM L) {k m j : ℕ} [NeZero k] [NeZero m]
    {s b u ε : ℝ}

def profileAt (j : ℕ) (s : ℝ) (x : Labels k L) (h : Mark (Fin k)) :=
  moment M.prior.weight (M.posn j s h x)

def accurate (j : ℕ) (s ε : ℝ) (U : I → Mark (Fin k)) (x : Labels k L) (v : Fans k m) :=
  ∀ i l, l ≤ 2*j → |measurements j (U i) v l - M.profileAt j s x (U i) l| ≤ ε

theorem single_tail (sm : Small (s/k) b) (hb : ∀ a i, M.kernel a i ≤ b)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (he : 2*u + 2*s^2*b^2/k ≤ ε)
    (h : Mark (Fin k)) (x : Labels k L) {l : ℕ} (hl : l ≤ 2*j) :
    prob (M.spokes m s x) (fun v =>
      ε < |measurements j h (leaves v) l - M.profileAt j s x h l|) ≤ 2*exp (-(u^2*m)) := by
  let f := fun z : L × Obs (Fin k) => pgf h (l*Net.unit j) z.2
  apply le_trans _ (iid_tail (m := m) (M.freshLaw s x) (f := f)
    (fun z => pgf_interval h (level_bound hl) z.2) hu)
  apply prob_mono
  intro v hv
  change 2*u ≤ |measurements j h (leaves v) l - (M.freshLaw s x).expect f|
  have ha : |(M.freshLaw s x).expect f - M.profileAt j s x h l| ≤ 2*s^2*b^2/k :=
    M.fresh_moment sm hb h x hl
  linarith only [hv,ha,he,abs_sub_le (measurements j h (leaves v) l)
    ((M.freshLaw s x).expect f) (M.profileAt j s x h l)]

theorem validation_tail [Fintype I] (sm : Small (s/k) b) (hb : ∀ a i, M.kernel a i ≤ b)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (he : 2*u + 2*s^2*b^2/k ≤ ε)
    (U : I → Mark (Fin k)) (x : Labels k L) (j : ℕ) :
    prob (M.spokes m s x) (fun v => ¬ M.accurate j s ε U x (leaves v)) ≤
      Fintype.card I * ((2*(j:ℝ)+1)*2*exp (-(u^2*m))) := by
  let A := fun (i : I) (l : Fin (2*j+1)) (v : Batch L k m) =>
    ε < |measurements j (U i) (leaves v) l.val - M.profileAt j s x (U i) l.val|
  have h (i : I) := any_bound (M.spokes m s x) (A i) (fun l =>
    M.single_tail sm hb hu he (U i) x (Nat.le_of_lt_succ l.isLt))
  have h' := any_bound (M.spokes m s x) (fun i v => ∃ l, A i l v) h
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← mul_assoc _ 2] at h'
  apply le_trans _ h'
  apply prob_mono
  intro v hv
  unfold accurate at hv
  push Not at hv
  obtain ⟨i,l,hl,h⟩ := hv
  exact ⟨i,⟨l,Nat.lt_succ_of_le hl⟩,h⟩

end SBM
end Visibility

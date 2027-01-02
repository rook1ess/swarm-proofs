module
public import Visibility.FieldParameters

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace FieldParameters
open Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {T c : ℝ}
    {Y Z : Type} [Fintype Y] [Fintype Z]
    (P : FieldParameters M T c Z) (W : Side L Y) {t : ℝ} {n : ℕ} [NeZero n]

instance pins_ne : NeZero P.m := ⟨P.hm.ne'⟩
instance rounds_ne : NeZero P.r := ⟨P.hr.ne'⟩

def extra (v : Msg L) := Side.bit M P.se (fun a i => (P.box a i).2) v

def value (t : ℝ) (n : ℕ) [NeZero n] := W.smooth P.U M t P.m n P.r
def grad (t : ℝ) (n : ℕ) [NeZero n] := W.rate P.U M t P.m n P.r
def law (t : ℝ) (n : ℕ) [NeZero n] := W.smoothedLaw P.U M t P.m n P.r

theorem deriv (sm : Small (t/n) P.b) :
    HasDerivAt (fun s => P.value W s n) (P.grad W t n) t :=
  W.smooth_deriv P.U M P.m n P.r sm (fun a i => (P.box a i).2)

theorem value_upper (sm : Small (t/n) P.b) :
    P.value W t n ≤ W.density M t P.m n + c := by
  have hp := P.se.pos
  apply (W.smooth_upper P.U M P.m n P.r _ P.suite.2 sm (fun a i => (P.box a i).2)).trans
  · exact add_le_add le_rfl P.cost
  · positivity

theorem extra_bound (sm : Small (t/n) P.b) (v : Msg L) (hv : v ∈ P.S) :
    P.value (W.append (P.extra v)) t n - P.value W t n ≤
      P.η * (M.probe (P.law W t n) v + 2*P.α) := by
  apply (W.smooth_bit P.U M P.m P.r sm P.se (fun a i => (P.box a i).2) v
    (P.suite.1 v hv)).trans
  apply mul_le_mul_of_nonneg_left _ P.se.pos.le
  unfold law
  linarith [P.length,P.bit]

theorem close_H (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      M.H (P.law W t n) ≤ P.grad W t n + P.α + P.S.card * (6*P.α) + 2*P.δ := by
  have h (v : Msg L) (k : Fin P.r) := (W.rounds P.U k.val).column_concentration (P.extra v) M
    hT P.low P.d1 P.high P.box P.hm (mul_pos P.se.pos P.tol)
  have hh : ∀ᶠ n in atTop, ∀ v ∈ P.S, ∀ k : Fin P.r, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      (W.rounds P.U k.val).columnDev (P.extra v) M t P.m n ≤ n*(P.η*P.α) :=
    P.S.eventually_all.mpr fun v _ => eventually_all.mpr (h v)
  filter_upwards [P.slope,hh] with n hn ha
  intro inst t ht
  obtain ⟨sm,he⟩ := hn t ht.1 ht.2
  have hf (v : Msg L) (hv : v ∈ P.S) : W.avgFluct P.U M t P.m n P.r v ≤ 6*P.α := by
    apply (W.fluctuation_walk P.U M P.m P.r sm P.se (fun a i => (P.box a i).2) v
      (P.suite.1 v hv) (ε := P.α) (fun k => ha v hv k t ht)).trans
    linarith [P.length,P.bit]
  apply (W.smooth_derivative P.U M P.m P.r P.low sm P.box P.grid hf).trans
  exact add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) le_rfl

end FieldParameters
end Visibility

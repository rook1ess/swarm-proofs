module

public import Astra.LawMean

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary Direction MeasureTheory

theorem after_support {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteLaw X) (K : X → FiniteLaw Y) {F : FiniteLaw X → ℝ} (hf : HasSupport F) :
    F p ≤ p.after K F := by
  obtain ⟨g,hg,hle⟩ := hf p
  rw [← hg,← p.after_linear K]
  exact expect_mono _ fun y => hle _

namespace Sym
variable {L V : Type*} [Fintype L] [Fintype V] [DecidableEq L] [Nontrivial L]
    (S : Sym L) {n : ℕ} [NeZero n] (B : Signal (Labels n L) V)
    {t : ℝ} (s : Small (t/n) S.upper) {v d ε c : ℝ} {T : Finset (Msg L)}

theorem window_integral (f : Msg L → ℝ) (j : ℕ) :
    ∫ u, f u ∂(S.windowLaw B s j).toMeasure =
      (S.model.iid n).after (S.data B s).send (fun r =>
        r.after ((noisy S n).copies j).send (fun q => ∫ u, f u ∂(empirical q).toMeasure)) := by
  rw [windowLaw,avgBelief_int,data,padded,Signal.after_swap,Signal.after_both]
  rfl

theorem window_order {j k : ℕ} (h : j ≤ k) :
    Refines (S.windowLaw B s j) (S.windowLaw B s k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  intro f hf
  rw [window_integral,window_integral]
  apply expect_mono
  intro y
  dsimp only
  rw [Signal.copies_add]
  apply expect_mono
  intro z
  let p := ((S.model.iid n).posterior (S.data B s).send y).posterior ((noisy S n).copies j).send z
  have hh := empirical_le p ((noisy S n).copies m).send f hf
  rw [avgBelief_int] at hh
  exact hh

def smoothLaw (j m : ℕ) [NeZero m] :=
  lawMean (uniform (Fin m)) (fun i => S.windowLaw B s (j+i.val))

theorem smooth_centered (j m : ℕ) [NeZero m] : Centered (S.smoothLaw B s j m) :=
  lawMean_centered _ _ (fun _ => S.avg_centered _)

theorem smooth_lower (hb : B.Stable v d) (hc : Tiny L c) (hT : S.ProbeNet ε T)
    (j m k : ℕ) [NeZero m] [NeZero k] :
    S.Hamiltonian (S.smoothLaw B s j m) - S.smoothSlope B j m t ≤
    S.smoothedError n m k T.card (v+(j+m : ℕ)*(2*S.width)^2)
      (d+(j+m : ℕ)*(2*S.width/n)) t c ε := by
  have he := S.smooth_error B s hb hc hT j m k
  rw [abs_sub_comm] at he
  refine (sub_le_sub ?_ le_rfl).trans ((le_abs_self _).trans he)
  apply S.ordered_jensen
  intro a b
  exact (le_total (j+a.val) (j+b.val)).imp (S.window_order B s) (S.window_order B s)

theorem smooth_mark {Y : Type*} [Fintype Y] (D : Direction L Y)
    (j m : ℕ) [NeZero m] :
    S.smoothValue (B.both (D.mark S n)) j m t - S.smoothValue B j m t =
      S.coupling (S.smoothLaw B s j m) D.law / n := by
  unfold smoothValue smoothLaw
  rw [← expect_sub,S.coupling_mix,← expect_div]
  apply expect_congr
  intro i
  let a := j+i.val
  have he : S.enrich (S.padded (B.both (D.mark S n)) a) t =
      S.enrich ((S.padded B a).both (D.mark S n)) t := by
    rw [S.enrich_cost _ s,S.enrich_cost _ s]
    unfold data padded
    rw [Signal.cost_both _ (S.graphSignal s),Signal.cost_both _ (S.graphSignal s),
      Signal.cost_swap B (D.mark S n),Signal.after_swap B (D.mark S n)]
  rw [he]
  exact S.graph_mark _ s D

end Sym
end Astra

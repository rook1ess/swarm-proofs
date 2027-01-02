module
public import Visibility.LogShift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}


open MonoRay

def logLink : C(Msg L,C(Msg L,ℝ)) :=
  (⟨fun p => log (M.link p.1 p.2),M.link_cont.log
    (fun p => (M.link_pos p.1 p.2).ne')⟩ : PairTest L).curry

def coeff (w : Msg L) (i : L) : C(Msg L,ℝ) :=
  ⟨fun u => w.val i*M.field i u,continuous_const.mul (M.field_cont i)⟩

theorem coeff_pos (hw : Interior w) (i : L) (u : Msg L) : 0 < coeff M w i u :=
  mul_pos (hw i) (M.field_pos _ _)

theorem logLink_turn [Nonempty L] (hw : Interior w) (g : L → ℝ) (s : ℝ) :
    logLink M (turn w (s • g)) =
      logRay g (coeff M w) (coeff_pos M hw) s - log (normal w (s • g)) • (1 : C(Msg L,ℝ)) := by
  have h (u : Msg L) :
      M.link (turn w (s • g)) u = ray g (coeff M w) s u / normal w (s • g) := by
    rw [SBM.link,ray_eval,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change w.val i * exp (s*g i) / _ * _ = exp (s*g i) * (w.val i * M.field i u) / _
    rw [div_mul_eq_mul_div,mul_comm (w.val i),mul_assoc]
  ext u
  change log (M.link _ _) = log (ray g (coeff M w) s u) - log _ * 1
  rw [h,log_div (ray_positive g _ (coeff_pos M hw) s u).ne' (normal_pos _ _).ne',mul_one]

theorem turn_extension (E : Dual L) (h₁ : E 1 = 0) (hw : Interior w) (g : L → ℝ)
    (hn : ∀ n : ℕ, E (logLink M (turn w ((n:ℝ) • g))) = 0) (s : ℝ) :
    E (logLink M (turn w (s • g))) = 0 := by
  obtain ⟨i,_⟩ := SBM.some_pos w
  let _ : Nonempty L := ⟨i⟩
  have he (z : ℝ) :
      E (logLink M (turn w (z • g))) = E (logRay g (coeff M w) (coeff_pos M hw) z) := by
    rw [logLink_turn M hw,map_sub,map_smul,h₁,smul_zero,sub_zero]
  rw [he]
  exact integer_extension E g _ (coeff_pos M hw) h₁ (fun n => (he n).symm.trans (hn n)) s

end Leaf
end Visibility

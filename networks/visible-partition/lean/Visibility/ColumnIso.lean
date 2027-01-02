module
public import Visibility.ProbeFluctuation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Astra.Binary Pin
variable {L Y Z R : Type*} [Fintype L] [Fintype Y] [Fintype Z] [Fintype R]
    {W : Side L Y} {U : Side L Z}

def Iso.column (h : W.Iso U) (n : ℕ) : (W.column n).Iso (U.column n) where
  e := (Equiv.refl (Fin n)).arrowCongr h.e
  channel x y := Finset.prod_congr (s₂ := Finset.univ) rfl
    (fun i _ => h.channel (x i) (y i))
  base y := Finset.prod_congr (s₂ := Finset.univ) rfl (fun i _ => h.base (y i))

def Iso.unit (W : Side L Y) : (W.append (empty L)).Iso W where
  e := ⟨Prod.fst,fun y => (y,()),fun _ => rfl,fun _ => rfl⟩
  channel x y := by
    change (W.kernel x).weight y.1 * ((empty L).kernel x).weight y.2 = (W.kernel x).weight y.1
    simp [empty,uniform]
  base y := by
    change W.base.weight y.1 * (empty L).base.weight y.2 = W.base.weight y.1
    simp [empty,uniform]

def Iso.rotate (W : Side L Y) (U : Side L Z) (V : Side L R) :
    ((W.append U).append V).Iso ((W.append V).append U) :=
  (Iso.assoc W U V).trans (((Iso.refl W).prod (Iso.comm U V)).trans (Iso.assoc W V U).symm)

variable [DecidableEq L] (M : SBM L) (t : ℝ) (m n : ℕ) [NeZero n] (h : W.Iso U)

include h in
theorem Iso.density_eq : W.density M t m n = U.density M t m n := by
  have he : W.graphPrice M (n := n) t = U.graphPrice M t := by
    funext Q
    rw [graphPrice,graphPrice,(h.column n).info_eq,(h.column n).condition_eq]
  rw [density,density,he]

include h in
theorem Iso.observe_eq (F : Eval (Labels n L)) :
    W.observe M t m F = U.observe M t m F :=
  (h.column n).condition_eq (M.iid n) _

include h in
theorem Iso.mean_eq [NeZero m] : W.meanLaw M t m n = U.meanLaw M t m n := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [mean_eval _ _ _ _ _ f.continuous,mean_eval _ _ _ _ _ f.continuous,h.observe_eq M t m n]

end Side
end Visibility

module
public import Visibility.ClockIdentity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


def flip (w : Children L k) : Children L k := fun i => w i.rev

theorem flip_list (w : Children L k) :
    List.ofFn (flip w) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  intro i hi h
  simp [List.getElem_reverse,flip]
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

theorem flip_integral (μ : Law L) (f : Children L k → ℝ) :
    (∫ w, f w ∂draws μ k) = ∫ w, f (flip w) ∂draws μ k := by
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Msg L) Fin.revPerm
  have hp : MeasurePreserving T (draws μ k) (draws μ k) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => μ.toMeasure) Fin.revPerm
  have he (w : Children L k) : T w = flip w := by
    funext i
    obtain ⟨l,rfl⟩ := Fin.revPerm.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply,flip,Fin.revPerm_apply,Fin.rev_rev]
  rw [← hp.integral_comp']
  simp only [he]

def chain : List (Msg L) → Msg L → Msg L → ℝ
  | [], u, v => M.link u v
  | z :: p, u, v => M.link z u * chain p (attach M z u) v

theorem chain_value (w : Children L k) (u v : Msg L) :
    chain M (List.ofFn w) u v = value M w u v := by
  induction k generalizing u with
  | zero => simp [chain,value,weight,send]
  | succ k ih =>
    rw [← prepend_drop w,prepend,List.ofFn_cons,chain,ih]
    exact (value_prepend M (w 0) (drop w) u v).symm

theorem chain_last (p : List (Msg L)) (z u v : Msg L) :
    chain M (p ++ [z]) u v = M.link z v * chain M p u (attach M z v) := by
  induction p generalizing u with
  | nil =>
    have he : productField M u v = productField M v u := funext fun _ => mul_comm _ _
    have hx := congrArg (fun h => linearTest h z) he
    simp only [List.nil_append,chain,M.link_comm u (attach M z v)]
    simpa only [product_mass] using hx.symm
  | cons a p ih =>
    rw [List.cons_append,chain,chain,ih,mul_left_comm]

theorem chain_reverse (p : List (Msg L)) (u v : Msg L) :
    chain M p.reverse u v = chain M p v u := by
  induction p generalizing v with
  | nil => simp only [List.reverse_nil,chain,M.link_comm u v]
  | cons a p ih => rw [List.reverse_cons,chain_last,chain,ih]

theorem value_flip (w : Children L k) (u v : Msg L) :
    value M (flip w) u v = value M w v u := by
  rw [← chain_value,flip_list,chain_reverse,chain_value]

end Walk
end Visibility

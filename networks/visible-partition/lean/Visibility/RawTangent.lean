module
public import Visibility.RawProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L]

omit [Fintype L] in
theorem along_zero (g : L → ℝ) (j : L) (c : ℝ) : along g j c 0 = g :=
  funext fun a => by simp [along]

theorem raw_derivative (hd : 0 < d) (j : L) (c s : ℝ) (hg : Box d b (along g j c s))
    (x : Fin (k+2) → L) :
    HasDerivAt (fun u => raw hd (along g j c u) x)
      ((-((k:ℝ)+1)*c) • raw hd (along g j c s) (headLabel j x)) s := by
  let h := fun a => if a=j then c else 0
  let p := line g h s
  let U := ∏ i, position (x i)
  have he := (reciprocal_deriv hd g h s hg).fun_pow (k+1)
  have hv := (hasDerivAt_const s U).mul he
  convert hv using 1
  · rfl
  change (-((k:ℝ)+1)*c) • raw hd p (headLabel j x) = _
  rw [raw_more,raw,zero_mul,zero_add]
  change (-((k:ℝ)+1)*c) • (position j * (U * reciprocal hd p ^ (k+1)) * reciprocal hd p) =
    U * (((k+1:ℕ):C(Msg L,ℝ)) * reciprocal hd p ^ k *
      (-(price h * reciprocal hd p * reciprocal hd p)))
  unfold h
  rw [price_dir]
  ext u
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,ContinuousMap.natCast_apply,smul_eq_mul,Nat.cast_succ]
  rw [pow_succ]
  ring

theorem raw_eval_deriv (D : Dual L) (hd : 0 < d) (j : L) (c s : ℝ)
    (hg : Box d b (along g j c s)) (x : Fin (k+2) → L) :
    HasDerivAt (fun u => D (raw hd (along g j c u) x))
      ((-((k:ℝ)+1)*c) * D (raw hd (along g j c s) (headLabel j x))) s := by
  have he := D.hasFDerivAt.comp_hasDerivAt s (raw_derivative hd j c s hg x)
  rw [map_smul,smul_eq_mul] at he
  exact he

end ReplicaMetric
end Visibility

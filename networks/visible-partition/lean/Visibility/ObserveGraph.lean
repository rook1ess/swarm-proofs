module
public import Visibility.ObserveStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin Grow Astra.Binary

namespace SBM
variable {L : Type*} [Fintype L] {n : ℕ} (M : SBM L) {t b : ℝ}
variable (hn : 0 < (n:ℝ)) (sm : Small (oldDensity n t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
include hn sm hu

theorem after_graph (P : FiniteLaw (Labels n L)) (g : Graph (n+1)) :
    let s := oldDensity n t
    let h := (split n g).1
    let y := (split n g).2
    (M.extend P).posterior (M.channel t) g = M.after s (P.posterior (M.channel s) h) y := by
  intro s h y
  let Q := P.posterior (M.channel s) h
  apply weights_ext
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.consEquiv (n := n) (fun _ => L)).surjective z
  have hp : 0 < ((M.extend P).output (M.channel t)).weight g := by
    rw [M.output_split hn]
    exact mul_pos (M.positive_output sm hu _ _) (M.birth_pos sm hu _ _)
  apply mul_left_cancel₀ hp.ne'
  rw [bayes,M.output_split hn]
  change (M.extend P).weight (Grow.cons a x) * (M.channel t (Grow.cons a x)).weight g =
    (P.output (M.channel s)).weight h * (M.birth s Q).weight y *
      ((M.extend Q).posterior (M.inspect s) y).weight (Grow.cons a x)
  rw [M.extend_cons,M.channel_split hn,← M.inspect_output,mul_assoc ((P.output (M.channel s)).weight h),bayes,
    M.extend_cons,M.inspect_cons]
  change M.prior.weight a * P.weight x * ((M.channel s x).weight h * (M.fan s a x).weight y) =
    (P.output (M.channel s)).weight h * (M.prior.weight a * Q.weight x * (M.fan s a x).weight y)
  have he : (P.output (M.channel s)).weight h * Q.weight x =
      P.weight x * (M.channel s x).weight h := P.bayes (M.channel s) x h
  linear_combination -(M.prior.weight a * (M.fan s a x).weight y) * he

def inspectTest (t : ℝ) (F : Eval (Labels (n+1) L)) : Eval (Labels n L) :=
  fun Q => (M.birth t Q).expect fun y => F (M.after t Q y)

theorem condition_split (P : FiniteLaw (Labels n L)) (F : Eval (Labels (n+1) L)) :
    let s := oldDensity n t
    condition (M.channel t) F (M.extend P) =
      condition (M.channel s) (M.inspectTest s F) P := by
  intro s
  rw [condition,expect,← (split n).symm.sum_comp,Fintype.sum_prod_type,condition,expect]
  apply Finset.sum_congr rfl
  intro h _
  rw [inspectTest,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [M.after_graph hn sm hu,M.output_split hn,(split n).apply_symm_apply,mul_assoc]

end SBM
end Visibility

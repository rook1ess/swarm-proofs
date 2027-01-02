module
public import Visibility.SplitChannel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Grow Pin GraphKL Astra.Binary

theorem chain_equiv {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (e : Z ≃ X × Y) (P R : FiniteLaw Z) (p r : FiniteLaw X)
    (q : X → FiniteLaw Y) (w : FiniteLaw Y)
    (hP : ∀ z, P.weight z = p.weight (e z).1 * (q (e z).1).weight (e z).2)
    (hR : ∀ z, R.weight z = r.weight (e z).1 * w.weight (e z).2)
    (hp : ∀ x, 0 < p.weight x) (hr : ∀ x, 0 < r.weight x)
    (hq : ∀ x y, 0 < (q x).weight y) (hw : ∀ y, 0 < w.weight y) :
    KL P R = KL p r + p.expect fun x => KL (q x) w := by
  rw [KL,expect,← e.symm.sum_comp,Fintype.sum_prod_type,KL,← expect_add,expect]
  apply Finset.sum_congr rfl
  intro x _
  rw [KL,← (q x).expect_const (Real.log (p.weight x / r.weight x)),← expect_add,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [hP,hR,e.apply_symm_apply]
  dsimp only
  rw [mul_div_mul_comm,Real.log_mul (div_pos (hp _) (hr _)).ne'
    (div_pos (hq _ _) (hw _)).ne',mul_assoc]

namespace SBM
variable {L : Type*} [Fintype L] {n : ℕ} (M : SBM L) {t b : ℝ}

theorem output_split (hn : 0 < (n:ℝ)) (t : ℝ) (P : FiniteLaw (Labels n L))
    (g : Graph (n+1)) :
    let s := oldDensity n t
    let h := (split n g).1
    let y := (split n g).2
    ((M.extend P).output (M.channel t)).weight g =
      (P.output (M.channel s)).weight h * (M.birth s (P.posterior (M.channel s) h)).weight y := by
  intro s h y
  change (M.extend P).expect (fun x => (M.channel t x).weight g) = _
  rw [M.extend_eval]
  change _ = _ * M.prior.expect (fun a => (P.posterior (M.channel s) h).expect
    (fun x => (M.fan s a x).weight y))
  rw [← expect_mul_left]
  apply expect_congr
  intro a
  simp only [M.channel_split hn]
  exact (path_weight P (M.channel s) (M.fan s a) h y).symm

theorem positive_output (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (P : FiniteLaw (Labels n L)) (g : Graph n) : 0 < (P.output (M.channel t)).weight g := by
  apply expect_pos
  intro x
  rw [Model.channel_eq]
  apply trial_pos
  intro i
  exact ⟨mul_pos sm.pos (M.positive _ _), (sm.bound (hu _ _)).trans_lt (by norm_num)⟩

def graphCost (t : ℝ) (P : FiniteLaw (Labels n L)) :=
  KL (P.output (M.channel t)) (reference (Edge n) (t/n))

theorem graph_chain (hn : 0 < (n:ℝ)) (sm : Small (t/((n+1:ℕ):ℝ)) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (P : FiniteLaw (Labels n L)) :
    let s := oldDensity n t
    M.graphCost t (M.extend P) =
      M.graphCost s P + condition (M.channel s) (M.birthKL s) P := by
  intro s
  have hsm : Small (s/n) b := by unfold s; rw [old_rate hn];exact sm
  exact chain_equiv (split n) _ _ _ _ (fun h => M.birth s (P.posterior (M.channel s) h))
    (reference (Fin n) (s/n)) (M.output_split hn t P) (reference_split hn t)
    (M.positive_output hsm hu P) (null_pos hsm.domain)
    (fun _ => M.birth_pos hsm hu _) (null_pos hsm.domain)

end SBM
end Visibility

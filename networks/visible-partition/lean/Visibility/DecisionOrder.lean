module
public import Visibility.DecisionStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Grow Astra.Binary
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {t b B s : ℝ} {n m N : ℕ} [NeZero n]

omit [DecidableEq L] in
theorem thin (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (P : FiniteLaw (Labels n L)) :
    condition (M.channel s) D.value P ≤ condition (M.channel t) D.value P := by
  choose a ha using fun g => D.optimal (P.posterior (M.channel s) g)
  have hr : s/t ∈ Set.Icc (0:ℝ) 1 := ⟨(div_pos hs ht).le,(div_le_one ht).mpr hst⟩
  let K := mask (s/t) (Edge n)
  have h (x : Labels n L) :
      (M.channel s x).expect (fun g => D.gain (a g) x) =
        (M.channel t x).expect (fun g => K.expect (fun y => D.gain (a (keep g y)) x)) := by
    have hv (i : Edge n) : M.rate t x i ∈ Set.Icc (0:ℝ) 1 := by
      rw [Model.rate,mul_div_right_comm]
      exact Set.Ioo_subset_Icc_self (Side.valid_bit sm (M.positive _ _) (hu _ _))
    have he : (fun e => s/t*M.rate t x e) = M.rate s x := by
      funext e
      unfold Model.rate
      field_simp
    have hh := mask_mean hr hv (fun g => D.gain (a g) x)
    rw [he] at hh
    exact hh.symm
  rw [condition,condition]
  simp_rw [ha]
  rw [disintegrate P (M.channel s) (fun x g => D.gain (a g) x)]
  simp_rw [h]
  rw [← disintegrate P (M.channel t)
    (fun x g => K.expect fun y => D.gain (a (keep g y)) x)]
  apply expect_mono
  intro g
  rw [swap_expect]
  apply le_trans _ (K.expect_const _).le
  exact expect_mono _ fun _ => D.payoff_le _ _

theorem density_mono (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (m : ℕ) :
    D.decision M s m n ≤ D.decision M t m n := by
  rw [decision_eq,decision_eq,SBM.graphEval,SBM.graphEval,sample,sample,condition_pins,condition_pins]
  exact pins_mono _ _ _ _ (D.thin M ht hs hst sm hu)

theorem compare_size (hu : ∀ a i, M.kernel a i ≤ b)
    (hB : 0 ≤ B) (h : ∀ a i, |D.reward a i| ≤ B)
    (hm : 0 < m) (hs : 0 < s) (hnN : n ≤ N) (ht : 0 < t)
    (hd : s/n ≤ t/N) (sm : Small (t/N) b) :
    D.decision M s m n ≤ D.decision M t m N + ((N:ℝ)-n)*(D.loss B/n) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  induction N, hnN using Nat.le_induction generalizing t with
  | base =>
    rw [sub_self,zero_mul,add_zero]
    exact D.density_mono M ht hs ((div_le_div_iff_of_pos_right hn).mp hd) sm hu m
  | succ k hk ih =>
    have hp := (Nat.pos_of_ne_zero (NeZero.ne n)).trans_le hk
    have : NeZero k := ⟨hp.ne'⟩
    have hk' := Nat.cast_pos (α := ℝ) |>.mpr hp
    rw [← old_rate hk'] at sm hd
    apply (ih (old_pos ht hk') hd sm).trans
    have hle := D.grow_one M sm hu hB h hm
    have hv : D.loss B / k ≤ D.loss B / n :=
      div_le_div_of_nonneg_left (by unfold loss; positivity) hn (Nat.cast_le.mpr hk)
    rw [Nat.cast_succ]
    linarith

end Menu
end Visibility

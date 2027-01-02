module
public import Visibility.NearChannel
public import Visibility.MixedExposure
public import Visibility.ReplaceCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Perturb Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M N : SBM L) {s t b d : ℝ}
    {n D : ℕ} {f f' : L → ℝ} {B ε δ : ℝ}

omit [DecidableEq L] in
theorem prior_edit (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hn : 0 < (n:ℝ)) (hn' : 4*(b/n) ≤ 1) (h : M.Nearby N s t b d)
    {R : FiniteLaw L} (hr : ∀ a, (1-d)*M.prior.weight a + d*R.weight a = N.prior.weight a)
    (F : Sample n L → ℝ) :
    (N.joint n t).expect F =
      (mask d (Fin n)).expect fun c => (pi fun _ : Fin n => R).expect fun y =>
      (toss (propose b d c)).expect fun m =>
      (M.joint n s).expect fun z => (M.editGraph N s t b d c y m z.1 z.2).expect fun g =>
        F (replace c y z.1,g) := by
  rw [Model.joint,expect_bind,Model.iid,replace_mean ⟨hd.1.le,hd.2⟩ hr]
  apply expect_congr
  intro c
  apply expect_congr
  intro y
  rw [swap_expect (toss (propose b d c)) (M.joint n s)]
  simp only [Model.joint,expect_bind,Model.iid]
  apply expect_congr
  intro x
  rw [swap_expect (M.channel s x) (toss (propose b d c))]
  exact M.edit_channel N hs ht hb hd hn hn' h c y x (fun g => F (replace c y x,g))

theorem nearby_gain (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hn : 0 < (n:ℝ)) (hn' : 4*(b/n) ≤ 1) (h : M.Nearby N s t b d)
    (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) (htest : ∀ a, |f' a - f a| ≤ δ)
    (hε : 0 ≤ ε)
    (hc : ∀ S : Finset (Fin n), D*S.card ≤ n → ∀ W : Labels n L → Score n, reads S W →
      (M.joint n s).expect (fun z => correlation f (W z.1) z) ≤ ε)
    (X : Score n) :
    N.gain t f' X ≤ ε + (24*B*D*b + 2*B)*d + δ := by
  obtain ⟨R,hR⟩ := remainder hd.1 h.prior
  rw [gain,M.prior_edit N hs ht hb hd hn hn' h hR]
  let C := mask d (Fin n)
  let E := fun (c : Fin n → Bool) => toss (propose b d c)
  let A := fun m : Graph n => ((observed m).card:ℝ)
  let G := fun c => ε + B*D/n * (E c).expect A + labelCost B δ c
  apply le_trans (b := C.expect G)
  · refine expect_mono _ fun c => ?_
    apply le_trans _ ((pi fun _ : Fin n => R).expect_const (G c)).le
    apply expect_mono
    intro y
    have hg : G c = (E c).expect (fun m => ε + (B*D/n)*A m + labelCost B δ c) := by
      simp only [G,expect_add,expect_const,expect_mul_left]
    rw [hg]
    apply expect_mono
    intro m
    let K := M.editGraph N s t b d c y m
    have hu := M.random_cost hn hε hB hf hc (observed m) K (M.edit_reads N _ _ _ _ _ _ _) X
    apply le_trans _ (add_le_add hu (le_refl (labelCost B δ c)))
    conv_rhs => rhs; rw [← (M.joint n s).expect_const (labelCost B δ c)]
    rw [← expect_add]
    apply expect_mono
    intro z
    conv_rhs => rhs; rw [← (K z.1 z.2).expect_const (labelCost B δ c)]
    rw [← expect_add]
    exact expect_mono _ fun g => replace_cost hn hf htest X c y z.1 g
  · unfold G C
    simp only [expect_add,expect_const,expect_mul_left,cost_mean hn
      (show d ∈ Set.Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)]
    have hu := mul_le_mul_of_nonneg_left (observed_mean hd hb hn hn')
      (show 0 ≤ B*D/n by positivity)
    have he : B*D/n*(24*b*d*n) = 24*B*D*b*d := by field_simp
    unfold E A
    linarith

end SBM
end Visibility

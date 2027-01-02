module
public import Visibility.LogPrice

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary GraphKL Function

theorem prod_score {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq I]
    (K R : I → FiniteLaw Y) (hK : ∀ i y, 0 < (K i).weight y) (hR : ∀ i y, 0 < (R i).weight y)
    {D : ℝ} (h : ∀ i y, |log ((K i).weight y/(R i).weight y)| ≤ D) :
    Osc (fun z => log ((FiniteLaw.pi K).weight z / (FiniteLaw.pi R).weight z)) (fun _ => 2*D) := by
  let g := fun i y => log ((K i).weight y/(R i).weight y)
  have he (z : I → Y) :
      log ((FiniteLaw.pi K).weight z/(FiniteLaw.pi R).weight z) = ∑ i, g i (z i) := by
    change log ((∏ i, (K i).weight (z i)) / ∏ i, (R i).weight (z i)) = _
    rw [← Finset.prod_div_distrib,Real.log_prod
      (fun i _ => (div_pos (hK i (z i)) (hR i (z i))).ne')]
  intro z i a b
  dsimp only
  rw [he,he,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [update_self,update_self,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _ _) (h _ _))
  · intro j _ hj
    simp [update_of_ne hj]
  · simp

namespace SBM
variable {L : Type*} [Fintype L] {n : ℕ} (M : SBM L) {t b d : ℝ}

theorem net_osc (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (x : Labels n L) :
    Osc ((M.network sm (fun a i => (hw a i).2)).direct x)
      (fun _ => 2 * GraphKL.width d b) := by
  let q := t/n
  let K := fun e : Edge n => coin (q * M.weights n x e)
  let R := fun _ : Edge n => coin (q * 1)
  have hv := valid sm ((M.edge_box hw).bounded hd) x
  have hr : q*1 ∈ Set.Ioo (0:ℝ) 1 := by simpa only [mul_one] using sm.domain
  change Osc (fun g => log ((M.channel t x).weight g /
    (reference (Edge n) q).weight g)) _
  rw [Model.channel_eq]
  apply prod_score K R (fun i => Side.coin_positive (hv i)) (fun _ => Side.coin_positive hr)
  intro i y
  have hp := (M.edge_box hw x i)
  apply GraphKL.log_bound hd sm.top
  have h₁ := sm.pos
  have h₂ := sm.half
  have h₃ := sm.bound hp.2
  have h₄ := (hv i).1
  have h₅ := sm.top
  unfold K R q
  cases y <;> simp only [coin,clip_eq sm.pos.le sm.domain.2.le,clip_eq (hv i).1.le (hv i).2.le,
    Bool.false_eq_true,↓reduceIte,mul_one]
  · have h : 0 < 1-t/n := by linarith
    constructor
    · rw [le_div_iff₀ h]
      nlinarith
    · rw [div_le_iff₀ h]
      nlinarith
  · rw [mul_div_cancel_left₀ _ h₁.ne']
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

end SBM
end Visibility

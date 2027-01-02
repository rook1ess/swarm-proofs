module

public import Astra.OriginalMain

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

theorem payoff_garbled {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype A] [Nonempty A] (p : FiniteLaw X) {K : X → FiniteLaw Y} {R : X → FiniteLaw Z}
    (h : Garbled K R) (u : X → A → ℝ) (f : Y → A) : payoff p K u f ≤ optimum p R u := by
  obtain ⟨B,hB⟩ := h
  have he : payoff p K u f = (p.output R).expect (fun z =>
      (p.posterior R z).expect (fun x => (B z).expect (fun y => u x (f y)))) := by
    rw [disintegrate,payoff]
    exact p.expect_congr fun x => by rw [hB,output_expect]
  rw [he,optimum,payoff_eq]
  apply expect_mono
  intro z
  rw [swap_expect]
  exact ((B z).expect_mono (fun y => decision_max p R u z (f y))).trans_eq
    ((B z).expect_const _)

namespace EdgeNoise

def pass (c d : ℝ) (y : Bool) := coin (if y then c+d else d)

theorem pass_weight {c d p : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : c+d ≤ 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (y : Bool) :
    (coin p).expect (fun z => (pass c d z).weight y) = (coin (c*p+d)).weight y := by
  have h₁ := add_nonneg hc hd
  have h₂ := add_nonneg (mul_nonneg hc hp.1) hd
  have h₃ : c*p+d ≤ 1 := (add_le_add_left (mul_le_of_le_one_right hc hp.2) d).trans hb
  rw [coin_mean hp]
  cases y <;> simp [pass,coin,clip_eq h₁ hb,clip_eq hd (by linarith : d ≤ 1),clip_eq h₂ h₃]
    <;> ring

def alter (n : ℕ) (c d : ℝ) (g : Graph n) := pi fun e => pass c d (g e)

theorem channel {L : Type} [Fintype L] {M N : Model L} {n : ℕ} {s t c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : c+d ≤ 1)
    (hm : ∀ (x : Labels n L) e, M.rate s x e ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ (x : Labels n L) e, N.rate t x e = c*M.rate s x e+d) :
    Garbled (N.channel (n := n) t) (M.channel s) := by
  refine ⟨alter n c d,fun x => ?_⟩
  apply weights_ext
  intro g
  change (∏ e, (coin (N.rate t x e)).weight (g e)) = (M.channel s x).expect
    (fun z => ∏ e, (pass c d (z e)).weight (g e))
  rw [M.independent_edges s x (fun e a => (pass c d a).weight (g e))]
  exact Finset.prod_congr rfl fun e _ => by rw [he,pass_weight hc hd hb (hm x e)]

end EdgeNoise
end Astra

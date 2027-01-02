module
public import Visibility.MinorTensor
public import Visibility.LabelDepth
public import Visibility.Thinning

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
variable {ρ c d p q a : ℝ}

def tossAfter (ρ a : ℝ) (x : Bool) := coin (if x then ρ+a else a)

def channel (ρ c : ℝ) (n : ℕ) (g : Graph n) :=
  pi fun e => tossAfter ρ (c/n) (g e)

theorem coin_minor (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (he : q = ρ*p+a)
    (hd : 0 ≤ d) (h₁ : d*q ≤ a) (h₂ : d ≤ 1-(ρ+a)) :
    Minor (coin p) (tossAfter ρ a) (coin q) d := by
  have hl : ρ+a ≤ 1 := by linarith
  have hh : a ≤ 1 := by linarith
  have h₃ := mul_le_of_le_one_right hd (sub_le_self 1 hq.1)
  constructor
  · apply weights_ext
    intro y
    simp only [output,coin_mean hp,tossAfter]
    cases y <;> simp [coin,clip_eq hq.1 hq.2,clip_eq ha hh,clip_eq (add_nonneg hρ ha) hl]
      <;> rw [he] <;> ring
  · intro x y
    cases x <;> cases y <;>
      simp only [coin,tossAfter,Bool.false_eq_true,↓reduceIte,clip_eq hq.1 hq.2,
        clip_eq ha hh,clip_eq (add_nonneg hρ ha) hl] <;> linarith

end NoiseFloor

namespace SBM
open NoiseFloor
variable {L : Type*} [Fintype L] {M N : SBM L} {ρ c d t s : ℝ}

/-- A common graph channel with nonzero deletion and insertion probabilities.
N is the input model, M the observed output. -/
structure Shift (N : SBM L) (s : ℝ) (M : SBM L) (t ρ c : ℝ) : Prop where
  retained : ρ ∈ Set.Ioo (0:ℝ) 1
  extra : 0 < c
  source : 0 < s
  target : 0 < t
  prior : N.prior = M.prior
  kernel : ∀ i j, t*M.kernel i j = ρ*(s*N.kernel i j)+c

def MinorAt (N : SBM L) (s : ℝ) (M : SBM L) (t ρ c d : ℝ) (n : ℕ) :=
  ∀ (x : Labels n L) e, Minor (coin (N.rate s x e)) (tossAfter ρ (c/n))
    (coin (M.rate t x e)) d

theorem Shift.minor (h : N.Shift s M t ρ c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, N.MinorAt s M t ρ c d n := by
  obtain ⟨b,hb,hu⟩ := M.bound
  have hρ := h.retained
  have hc := h.extra
  have ht := h.target
  have hd := half_pos (sub_pos.mpr hρ.2)
  let δ := min ((1-ρ)/2) (c/(t*b))
  have h₁ : δ ≤ (1-ρ)/2 := min_le_left _ _
  have h₂ : δ*(t*b) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ : 0 < δ := lt_min hd (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [N.eventually_valid h.source.le,M.eventually_valid ht.le,
    (tendsto_natCast_atTop_atTop.const_div_atTop c).eventually_lt_const hd] with n hn hm hs x e
  apply coin_minor (hn x e) (hm x e) hρ.1.le (by positivity) _ hδ.le
  · rw [Model.rate,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hu _ _) ht.le) hδ.le).trans h₂) (Nat.cast_nonneg _)
  · linarith
  · rw [Model.rate,Model.rate,h.kernel]; ring

theorem Shift.output (h : N.Shift s M t ρ c) :
    ∀ᶠ n in atTop, (N.law n s).output (NoiseFloor.channel ρ c n) = M.law n t := by
  obtain ⟨_,_,hh⟩ := h.minor
  filter_upwards [hh] with n hn
  apply weights_ext
  intro g
  change (N.law n s).expect (fun r => (NoiseFloor.channel ρ c n r).weight g) =
    (M.iid n).expect (fun x => (M.channel t x).weight g)
  rw [Model.law,output_expect,Model.iid,Model.iid,h.prior]
  apply expect_congr
  intro x
  change ((N.channel s x).output (NoiseFloor.channel ρ c n)).weight g = _
  have he := pi_output (fun e => coin (N.rate s x e)) (fun _ => tossAfter ρ (c/n))
  simp only [(hn x _).output] at he
  exact congrArg (fun P => P.weight g) he

end SBM
end Visibility

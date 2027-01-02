module
public import Visibility.RatioDissipation
public import Visibility.DriftCell

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real Astra.Binary Dissipation
namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] (M : SBM L) (N : SBM U)
  {n : ℕ} {t s u d b : ℝ}

def relative (n : ℕ) (t : ℝ) :=
  kl (M.law n t).weight (N.law n t).weight
def lossRate (n : ℕ) (t : ℝ) :=
  dissipation Λ Real.log (N.law n t).weight (M.law n t).weight t

theorem relative_eq (hN : ∀ g, 0 < (N.law n t).weight g) :
    M.relative N n t = Pin.KL (M.law n t) (N.law n t) :=
  Drift.kl_weights hN

theorem mass_law (t : ℝ) (n : ℕ) :
    (M.law n t).weight = Binary.mass (M.iid n) (M.weights n) (t/n) := by
  rw [Model.law,Model.channel_eq];rfl

theorem valid_rates (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) :
    ∀ x, Valid (M.weights n x) (t/n) :=
  Drift.valid hd sm fun x e => hw (x e.val.1) (x e.val.2)

theorem interior (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) : ∀ g, 0 < (M.law n t).weight g := by
  rw [mass_law]
  exact Binary.mass_pos _ (M.valid_rates hd hw sm)

theorem relative_deriv (hd : 0 < d)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b) :
    HasDerivAt (M.relative N n) (M.lossRate N n t) t := by
  have hv := M.valid_rates hd hm sm
  have hw := N.valid_rates hd hn sm
  have hh := deriv_kl (mass_evolves (M.iid n) sm.pos hv)
    (mass_evolves (N.iid n) sm.pos hw) (Binary.mass_pos _ hv) (Binary.mass_pos _ hw)
  have hc := hh.comp t ((hasDerivAt_id' t).div_const (n:ℝ))
  have hz : (n:ℝ) ≠ 0 := by
    intro he
    have := sm.pos
    rw [he,div_zero] at this;exact (lt_irrefl _) this
  convert hc using 1
  · funext x
    rw [relative,M.mass_law,N.mass_law];rfl
  · rw [lossRate,M.mass_law,N.mass_law,dissipation,dissipation]
    field_simp

theorem law_ratio (hd : 0 < d)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b) :
    boundedRatio (M.law n t) (N.law n t) (2*b/(d/2)) := by
  intro g i hg
  have hv := M.valid_rates hd hm sm
  have hw := N.valid_rates hd hn sm
  rw [M.mass_law,N.mass_law,mass_odds _ sm.domain hv g i hg,mass_odds _ sm.domain hw g i hg]
  let m := Binary.predict (M.iid n) (M.weights n) (t/n) g i
  let l := Binary.predict (N.iid n) (N.weights n) (t/n) g i
  have hp := Binary.mass_pos (M.iid n) hv g
  have hq := Binary.mass_pos (N.iid n) hw g
  have hc := div_pos sm.pos (sub_pos.mpr sm.domain.2)
  have hx : m ∈ Set.Icc (d/2) (2*b) :=
    GraphKL.odds_range _ hd sm (fun x => hm (x i.val.1) (x i.val.2))
  have hy : l ∈ Set.Icc (d/2) (2*b) :=
    GraphKL.odds_range _ hd sm (fun x => hn (x i.val.1) (x i.val.2))
  apply le_trans _ (div_le_div₀ (mul_pos two_pos sm.hpos).le hx.2 (half_pos hd) hy.1)
  have hnz : (n:ℝ) ≠ 0 := by
    intro h
    have h' := sm.pos
    simp [h] at h'
  have ht : t ≠ 0 := by intro h;have h' := sm.pos;simp [h] at h'
  have hz := sub_pos.mpr sm.domain.2
  have h₁ := sub_pos.mpr ((div_lt_one (lt_of_le_of_ne (Nat.cast_nonneg n) hnz.symm)).mp sm.domain.2)
  exact le_of_eq (by unfold m l;field_simp)

end SBM
end Visibility

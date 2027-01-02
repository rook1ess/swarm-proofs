module

public import Astra.IncrementRange

@[expose] public section
noncomputable section
namespace Astra
open Grid Supply Binary Astra.Comp

theorem Grid.step_interval {g : ℕ → ℝ} (hg : Monotone g) {j k i l : ℕ}
    (ha : j-k ≤ i) (hb : i+l ≤ j+k) :
    g (i+l)-g i ∈ Set.Icc (0:ℝ) (span g k j) :=
  ⟨sub_nonneg.mpr (hg (Nat.le_add_right _ _)),sub_le_sub (hg hb) (hg ha)⟩

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] (x : State S n) {t M : ℝ} (s : Small (t/n) S.upper)
    {i j k : ℕ}

def varianceCost (M : ℝ) := 3*S.incrementCost M+2*(2*S.width)^2+3
omit [DecidableEq L] in
theorem varianceCost_pos (hm : 0 ≤ M) : 0 < S.varianceCost M := by
  have := S.incrementCost_pos hm
  unfold varianceCost; positivity

theorem variance_span (hx : Constructed x) (hi : i ∈ Set.Icc j (j+1))
    (hk : 0 < k) (hj : k+1 ≤ j) (h : Fits M t (x.supply.noise n i)) :
    let G := span (S.noiseSlope x.signal s) (4*k) j
    (k:ℝ)^2 * S.worstVar x s i ≤ S.varianceCost M*(n*G+k+(k*G)^2) := by
  intro G
  have hj' := hi.1
  have hi' := hi.2
  have ht := h.time
  have hm := (x.supply.noise n i).nonneg
  have hb := h.cap
  have hT : t ∈ Set.Icc (0:ℝ) M := ⟨ht,by linarith⟩
  have hM := ht.trans hT.2
  have hn := Grid.pos n
  have hw := x.mass_pos
  have he : n*x.mass+i ≤ n*M := by
    have hh : (x.supply.noise n i).mass ≤ M := by linarith
    rw [noise_mass,unitRate] at hh
    change x.mass + _ ≤ _ at hh
    field_simp at hh
    linarith
  have hu : (k:ℝ) ∈ Set.Icc (1:ℝ) (n*M) := by
    have hh : (k:ℝ) ≤ i := by exact_mod_cast (by omega : k ≤ i)
    exact ⟨by exact_mod_cast hk,by linarith [mul_nonneg hn.le hw]⟩
  let g := S.noiseSlope x.signal s
  have hg : Monotone g := S.noise_increasing _ _
  have hG : 0 ≤ G := sub_nonneg.mpr (hg (by omega : j-4*k ≤ j+4*k))
  have hv (l : ℕ) (hl : l ≤ i) (h₁ : j-4*k ≤ l) (h₂ : l+(k+2) ≤ j+4*k) :
      S.sensitivityCap n t (n*x.mass+l) k (g (l+(k+2))-g l) ≤ S.incrementCost M*(n*G+k) :=
    S.sensitivity_cap ⟨by positivity,(add_le_add le_rfl (Nat.cast_le.mpr hl)).trans he⟩ hT hu
      (step_interval hg h₁ h₂)
  let l := i-k-1
  have hl : i = l+k+1 := by unfold l;omega
  have hp := S.incrementCost_pos hM
  have hc := S.varianceCost_pos hM
  have hq : 0 < (k:ℝ) := by positivity
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hq)]
  apply S.worst_le x s i (by positivity)
  intro D
  rw [le_div_iff₀ (sq_pos_of_pos hq),mul_comm,hl]
  have hh := S.prediction_control x.signal s hx.budget D l k
  have h₁ := hv (l+k) (by omega) (by omega) (by omega)
  have h₂ := hv l (by omega) (by omega) (by omega)
  have h₃ : g (l+1+(k+k))-g (l+1) ∈ Set.Icc (0:ℝ) G :=
    step_interval hg (by omega) (by omega)
  have h₄ := pow_le_pow_left₀ (mul_nonneg hq.le h₃.1)
    (mul_le_mul_of_nonneg_left h₃.2 hq.le) 2
  apply hh.trans
  unfold varianceCost
  unfold g at *
  linarith only [h₁,h₂,h₄,mul_nonneg hp.le (sq_nonneg ((k:ℝ)*G)),
    mul_nonneg (sq_nonneg (2*S.width)) (mul_nonneg hn.le hG),
    mul_nonneg (sq_nonneg (2*S.width)) (sq_nonneg ((k:ℝ)*G)),mul_nonneg hn.le hG,hq]

end Sym
end Astra

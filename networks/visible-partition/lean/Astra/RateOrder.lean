module

public import Astra.KeepEdges

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}
open FiniteLaw

theorem mean_simulation (T : Sym L) (hg : ∀ᶠ k : ℕ in atTop,
    Garbled (S.model.channel (n := k+1) t) (T.model.channel u)) (hm : S.Mean t) :
    T.Mean u := by
  obtain ⟨δ,hδ,f,hf⟩ := hm
  refine ⟨δ,hδ,fun k => decision (T.model.iid (k+1)) (T.model.channel u)
    (accuracy (uniform (Fin (k+1)))),?_⟩
  filter_upwards [hg,hf] with k hk he
  exact he.trans (payoff_garbled (S.model.iid (k+1)) hk (accuracy (uniform (Fin (k+1)))) (f k))

theorem rate_domain {n : ℕ} [NeZero n] (ht : 0 < t) (hr : S.regular n t)
    (x : Labels n L) (e : Edge n) : S.model.rate t x e ∈ Set.Icc (0:ℝ) 1 := by
  have he := Binary.valid (S.small ht hr) (S.bounded n) x e
  have hv : S.model.rate t x e = (t/n)*S.model.weights n x e := by
    unfold Model.rate Model.weights;ring
  rw [hv]
  exact ⟨he.1.le,he.2.le⟩

theorem weaken_channel (T : Sym L) (h : S.r ≤ T.r) (ht : 0 < t) (hu : 0 < u)
    (hp : t*S.r < u*T.r) : ∀ᶠ k : ℕ in atTop,
    Garbled (S.model.channel (n := k+1) t) (T.model.channel u) := by
  let c := t*S.r/(u*T.r)
  let b := t-c*u
  have hv := mul_pos hu T.hr.1
  have hc : 0 < c := div_pos (mul_pos ht S.hr.1) hv
  have hc' : c < 1 := (div_lt_one hv).mpr hp
  have he : c*(u*T.r) = t*S.r := div_mul_cancel₀ _ hv.ne'
  have hb : 0 ≤ b := by
    apply nonneg_of_mul_nonneg_left _ T.hr.1
    unfold b
    linarith only [he,mul_le_mul_of_nonneg_left h ht.le]
  have he' := (tendsto_size.const_div_atTop b).eventually_lt_const (sub_pos.mpr hc')
  filter_upwards [T.regular_eventually u,he'] with k hk hkb
  let n := k+1
  have hd : c+b/n ≤ 1 := by change b/(n:ℝ) < 1-c at hkb;linarith
  apply EdgeNoise.channel hc.le (div_nonneg hb (Nat.cast_nonneg n)) hd (T.rate_domain hu hk)
  intro x e
  let w := C (x e.val.1) (x e.val.2)
  change t*(1+S.r*w)/n = c*(u*(1+T.r*w)/n)+b/n
  unfold b
  simp only [div_eq_mul_inv]
  linarith only [congrArg (fun y => y*w*(n:ℝ)⁻¹) he]

theorem signal_order (T : Sym L) (hq : 5 ≤ Fintype.card L) (h : S.r ≤ T.r) :
    T.r*T.threshold ≤ S.r*S.threshold := by
  by_contra! hg
  let t := S.threshold
  let u := (t*S.r/T.r+T.threshold)/2
  have hh : t*S.r/T.r < T.threshold := (div_lt_iff₀ T.hr.1).mpr (by unfold t;linarith)
  have ht : 0 < t := S.threshold_pos
  have hp : t*S.r/T.r < u := by unfold u;linarith
  have hu := (div_pos (mul_pos ht S.hr.1) T.hr.1).trans hp
  have he := S.weaken_channel T h ht hu ((div_lt_iff₀ T.hr.1).mp hp)
  have hm := S.mean_simulation T he (S.boundary_law hq).2.1
  have hl := ((T.recovery hq _ hu).2.2.1).mp hm
  unfold u at hl
  linarith

theorem threshold_strict (T : Sym L) (hq : 5 ≤ Fintype.card L) (h : S.r < T.r) :
    T.threshold < S.threshold := by
  apply lt_of_mul_lt_mul_left _ S.hr.1.le
  exact (mul_lt_mul_of_pos_right h T.threshold_pos).trans_le (S.signal_order T hq h.le)

end Astra.Sym

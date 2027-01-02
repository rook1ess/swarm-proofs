module
public import Visibility.Exchangeability

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)

abbrev AllLaws (L : Type*) [Fintype L] (R : ℝ) := Set.Icc (0 : ℝ) R × Law L

theorem bpValue_cont (R : ℝ) (f : C(Msg L,ℝ)) :
    Continuous (fun z : AllLaws L R => M.bpValue z.1.val z.2 f) := by
  let g := fun k (z : AllLaws L R) => pois z.1.val k *
    ∫ v, M.test z.1.val f v ∂draws z.2 k
  obtain ⟨u,hu,hb⟩ := M.uniform_test R f
  apply continuous_tsum (f := g) _ hu (fun i z => hb i _ z.1.property z.2)
  intro k
  apply ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
  apply joint_draws continuous_snd
  have h : Continuous (fun z : AllLaws L R × Children L k => (z.1.1.val,z.2)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  exact (M.mass_joint.mul (f.continuous.comp M.root_joint)).comp h

theorem bpValue_fixed {t : ℝ} (ht : 0 ≤ t) (f : C(Msg L,ℝ)) :
    Continuous (fun μ => M.bpValue t μ f) :=
  (M.bpValue_cont t f).comp ((continuous_const (y := (⟨t,ht,le_rfl⟩ : Set.Icc (0:ℝ) t))).prodMk
    continuous_id)

set_option maxHeartbeats 600000 in
theorem all_value_cont (R : ℝ) :
    Continuous (fun z : AllLaws L R => M.potential z.1.val z.2) := by
  let g := fun k (z : AllLaws L R) => pois z.1.val k * M.site z.1.val z.2 k
  have he (z : AllLaws L R) : M.psi z.1.val z.2 = ∑' k, g k z :=
    (M.site_sum z.1.property.1 z.2).tsum_eq.symm
  unfold potential
  simp only [he]
  apply Continuous.sub _ ((continuous_subtype_val.comp continuous_fst).mul
    (M.H_cont.comp continuous_snd))
  obtain ⟨u,hu,hb⟩ := M.uniform_site R 0
  apply continuous_tsum (f := g) _ hu (fun i z => hb i _ z.1.property z.2)
  intro k
  apply ((pois_cont k).comp (continuous_subtype_val.comp continuous_fst)).mul
  apply joint_draws (k := k) (μ := fun z : AllLaws L R => z.2)
    (f := fun z v => Λ (M.mass z.1.val v)) continuous_snd
  have h : Continuous (fun z : AllLaws L R × Children L k => (z.1.1.val,z.2)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
  have hΛ : Continuous (fun z : ℝ × Children L k => Λ (M.mass z.1 z.2)) :=
    ((M.mass_joint.mul (M.mass_joint.log fun z => (M.mass_pos z.1 z.2).ne')).sub
      M.mass_joint).add continuous_const
  exact hΛ.comp h

theorem uniform_density {F : ℝ → Law L → ℝ} {t ε : ℝ} (ht : 0 < t)
    (hF : ∀ R, Continuous (fun z : AllLaws L R => F z.1.val z.2))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ μ, |F (s n) μ - F t μ| ≤ ε := by
  let R := t+1
  have h₀ : t < R := lt_add_one _
  let u : Set.Icc (0:ℝ) R := ⟨t,ht.le,h₀.le⟩
  let G := (⟨_,hF R⟩ : C(AllLaws L R,ℝ)).curry
  have hc := tendsto_iff_norm_sub_tendsto_zero.mp (G.continuous.tendsto u)
  have hb := Metric.eventually_nhds_iff.mp (hc.eventually_lt_const hε)
  obtain ⟨δ,hδ,h⟩ := hb
  filter_upwards [hs.eventually (Ioo_mem_nhds ht h₀), (Metric.tendsto_nhds.mp hs δ hδ)] with n hn he μ
  let v : Set.Icc (0:ℝ) R := ⟨s n,hn.1.le,hn.2.le⟩
  exact (show |F (s n) μ - F t μ| ≤ ‖G v - G u‖ from (G v - G u).norm_coe_le_norm μ).trans
    (h (y := v) he).le

end SBM
end Visibility

module
public import Visibility.PulsePrice

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

variable (R : Side L Y) (hn : n*p ∈ Set.Ioo (0:ℝ) 1) (G : Side (Labels n L) O)


open ReplicaMetric

def pulseCost (hz : 0 ≤ z) : C(Msg X,ℝ) :=
  ⟨pulsePrice W V z,(uniform_pulse W V 1 hz).continuous
    (Eventually.of_forall (fun _ => Side.cost_cont _)).frequently⟩

theorem pulse_cost_tends (n : ℕ) [NeZero n] (hz : 0 ≤ z) :
    Tendsto (fun p => costTest (augmented W V n z p)) (𝓝[>] 0) (𝓝 (pulseCost W V hz)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr (uniform_pulse W V n hz)

theorem pulse_price_initial : pulseCost W V (z := 0) le_rfl = costTest W := by
  ext u
  change poissonAverage (charges (state u) W V) 0 = W.cost u
  rw [DegreeTest.at_zero,first_charge]
  exact W.coord_info u

def pulsePotential (t : ℝ) (hz : 0 ≤ z) (μ : Law L) :=
  M.potential t μ+M.bpValue t μ (pulseCost S H hz)

theorem marked_potential (ht : 0 ≤ t) (μ : Law L) :
    S.potential M t μ = M.potential t μ+M.bpValue t μ (costTest S) := by
  rw [Side.potential,S.psi_decomp M ht,SBM.potential]
  unfold costTest
  ring

theorem pulse_potential_zero (ht : 0 ≤ t) (μ : Law L) :
    pulsePotential M S H t (z := 0) le_rfl μ = S.potential M t μ := by
  rw [pulsePotential,pulse_price_initial,marked_potential M S ht]

theorem pulse_potential_tends (n : ℕ) [NeZero n] (ht : 0 ≤ t) (hz : 0 ≤ z)
    {u : ℝ → Law L} {μ : Law L} (hu : Tendsto u (𝓝[>] 0) (𝓝 μ)) :
    Tendsto (fun p => (augmented S H n z p).potential M t (u p)) (𝓝[>] 0)
      (𝓝 (pulsePotential M S H t hz μ)) := by
  let g := fun x : C(Msg L,ℝ) × Law L => ((⟨t,ht,le_rfl⟩ : Set.Icc (0:ℝ) t),x.2)
  have hg : Continuous g := continuous_const.prodMk continuous_snd
  have hf := Side.bp_family M (F := Prod.fst) continuous_fst hg
  have he := (pulse_cost_tends S H n hz).prodMk_nhds hu
  simp_rw [fun p => marked_potential M (augmented S H n z p) ht (u p)]
  exact ((M.potential_cont ht).continuousAt.tendsto.comp hu).add (hf.continuousAt.tendsto.comp he)

include sm hu in
theorem total_price_limit (m : ℕ) [NeZero m] (hz : 0 ≤ z) :
    Tendsto (fun p => (augmented S H m z p).graphPrice M t (M.iid n))
      (𝓝[>] 0) (𝓝 (n*priceGraph M S H n t z)) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  simpa only [ReplicaMetric.graphCost,mul_div_cancel₀ _ hn.ne'] using
    (price_common_limit M sm S H hu m hz).const_mul (n:ℝ)

end MarkFlow
end Visibility

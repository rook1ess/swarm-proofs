module
public import Visibility.WalkVanishing

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)

variable (hx : K x = x) (hy : K y = y) {w u v : Msg L}


theorem covers_vanish [DecidableEq L] (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (hb : d < b) (hr : ∀ g, Box d b g → readout μ g = readout ν g)
    {F : Dual L → ℝ} (hf : Covered hd b 1 F) : F (gap μ ν) = 0 := by
  let E := gap μ ν
  let R := radius E hd b 1
  have hR' : 0 ≤ R := radius_nonneg E hd hb.le le_rfl
  by_contra hz
  have hp : 0 < |F E| := abs_pos.mpr hz
  let ε := |F E|/(R+1)
  have hε : 0 < ε := div_pos hp (by positivity)
  obtain ⟨A,C,hA,_,ha⟩ := hf ε hε
  have hsig : signal hd A E = 0 :=
    signal_zero M hd hA hm hn (fun g hg => hr g (hA g hg))
  have hle : |F E| ≤ ε*R := by simpa only [hsig,mul_zero,add_zero] using ha E
  have he : ε*(R+1) = |F E| := div_mul_cancel₀ _ (by positivity)
  linarith only [hle,he,hε]

include hd in
theorem readout_identifies (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (hb : d < b) (hr : ∀ g, Box d b g → readout μ g = readout ν g) : μ = ν := by
  classical
  have he : gap μ ν = 0 := by
    apply vanishing
    intro k x
    have hg : Box d b (fun _ : L => d) := fun _ => ⟨le_rfl,hb.le⟩
    have hz := covers_vanish M hd hm hn hb hr (cover_atom hd hb le_rfl hg x)
    rw [scalar_atom hd hb.le,map_smul,smul_eq_mul] at hz
    rw [mul_one]
    exact (mul_eq_zero.mp hz).resolve_left hd.ne'
  apply Star.ext_law
  intro f
  apply sub_eq_zero.mp
  change gap μ ν f = 0
  rw [he]
  rfl

end Leaf
end Visibility

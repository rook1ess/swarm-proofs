module

public import Astra.Nonempty

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory

variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {u t : ℝ} {μ : Law L}

def slopeBound := S.coupling (reveal L) (reveal L) / 2

theorem slopeBound_pos : 0 < S.slopeBound := half_pos (S.coupling_pos reveal_ne)

theorem coupling_le (hm : Centered μ) :
    S.coupling μ μ / 2 ≤ S.slopeBound := by
  have h₁ := S.coupling_inc (refines_reveal hm) hm
  have h₂ := S.coupling_inc (refines_reveal hm) (reveal_centered (L := L))
  rw [S.coupling_comm (reveal L) μ] at h₁
  unfold slopeBound
  linarith

theorem F_increment (hu : 0 ≤ u) (hut : u ≤ t) :
    S.F t - S.F u ≤ (t-u)*S.slopeBound := by
  obtain ⟨ν,hf,he⟩ := S.attained (hu.trans hut)
  have h := S.F_support hu (hu.trans hut) hf
  have hle := mul_le_mul_of_nonneg_left (S.coupling_le hf.1) (sub_nonneg.mpr hut)
  linarith

omit [DecidableEq L] in
theorem F_convex : ConvexOn ℝ (Set.Ici 0) S.F := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have h : 0 ≤ a*x + b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  obtain ⟨ν,hf,he⟩ := S.attained h
  have h1 := mul_le_mul_of_nonneg_left (S.F_support hx h hf) ha
  have h2 := mul_le_mul_of_nonneg_left (S.F_support hy h hf) hb
  rw [← he]
  have h3 := congrArg (fun z => z*S.Φ (a*x+b*y) ν) hab
  have h4 := congrArg (fun z => z*((a*x+b*y)*(S.coupling ν ν/2))) hab
  linarith

theorem F_positive_below (ht : 0 < t) (hp : 0 < S.F t) :
    ∃ u ∈ S.positiveSet, u < t := by
  let d := min (t/2) (S.F t / (2*S.slopeBound))
  have hb := S.slopeBound_pos
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ t/2 := min_le_left _ _
  have hd₂ : d*(2*S.slopeBound) ≤ S.F t :=
    (le_div_iff₀ (by positivity : 0 < 2*S.slopeBound)).mp (min_le_right _ _)
  have hu : 0 < t-d := by linarith
  refine ⟨t-d,⟨hu,?_⟩,sub_lt_self _ hd⟩
  have h := S.F_increment hu.le (sub_le_self t hd.le)
  linarith

theorem positive_iff (ht : 0 < t) : 0 < S.F t ↔ S.threshold < t := by
  have hb : BddBelow S.positiveSet := ⟨0,fun _ hu => hu.1.le⟩
  constructor
  · intro hp
    obtain ⟨u,hu,he⟩ := S.F_positive_below ht hp
    exact lt_of_le_of_lt (csInf_le hb hu) he
  · intro h
    obtain ⟨u,hu,he⟩ := exists_lt_of_csInf_lt S.positive_nonempty h
    exact hu.2.trans_le (S.F_mono hu.1.le he.le)

theorem positive_fixed_iff (ht : 0 < t) :
    (∃ μ : Law L, S.Fixed t μ ∧ 0 < S.Φ t μ) ↔ S.threshold < t :=
  (S.F_pos_iff ht.le).symm.trans (S.positive_iff ht)

theorem zero_iff (ht : 0 < t) : S.F t = 0 ↔ t ≤ S.threshold := by
  rw [← not_lt, ← S.positive_iff ht]
  exact ⟨fun h => not_lt.mpr h.le,fun h => le_antisymm (not_lt.mp h) (S.F_nonneg ht.le)⟩

theorem at_threshold : S.F S.threshold = 0 := (S.zero_iff S.threshold_pos).mpr le_rfl

theorem at_threshold_nonpos (hf : S.Fixed S.threshold μ) : S.Φ S.threshold μ ≤ 0 :=
  (S.fixed_le S.threshold_pos.le hf).trans_eq S.at_threshold

theorem below_negative (ht : 0 < t) (h : t < S.threshold) (hf : S.Fixed t μ)
    (hm : μ ≠ trivialLaw L) : S.Φ t μ < 0 := by
  have he := S.F_support S.threshold_pos.le ht.le hf
  rw [S.at_threshold] at he
  have hp := mul_pos (sub_pos.mpr h)
    (half_pos (S.coupling_pos hm))
  linarith

end Astra.Sym

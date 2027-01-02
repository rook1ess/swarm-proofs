module
public import Visibility.EffectiveModel
public import Visibility.ParamChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin
variable {L C : Type*} [Fintype L] (M N : SBM L) {n j : ℕ} [NeZero n] {r d δ : ℝ}

def Packed (j : ℕ) (d : ℝ) (h : Mark (Fin n)) (x : Labels n L) :=
  ∃ a : Fin j → L, ∀ i k, i ≠ k → d ≤ |M.intensity h x (a i) - M.intensity h x (a k)|

theorem pack_mono (he : d ≤ r) {h : Mark (Fin n)} {x : Labels n L}
    (hp : M.Packed j r h x) : M.Packed j d h x := by
  obtain ⟨a,ha⟩ := hp
  exact ⟨a,fun i k hik => he.trans (ha i k hik)⟩

theorem pack_separated {π : Grouping L (Fin j)} {h : Mark (Fin n)} {x : Labels n L}
    (hp : M.Separated π d h x) : M.Packed j d h x := by
  refine ⟨point π,fun i k hik => hp (point π i,point π k) ?_⟩
  simpa only [cross,point_eq] using hik

theorem intensity_change (hc : M.Close N δ) (h : Mark (Fin n)) (x : Labels n L) (i : L) :
    |M.intensity h x i - N.intensity h x i| ≤ δ := by
  rw [intensity,intensity,← expect_sub]
  apply abs_expect_le
  intro k
  rw [← sub_mul,abs_mul,abs_of_nonneg (h.property k).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h.property k).2).trans (hc.2 _ _)

theorem pack_transfer (hc : M.Close N δ) (hd : d + 2*δ ≤ r)
    {h : Mark (Fin n)} {x : Labels n L} (hp : M.Packed j r h x) :
    N.Packed j d h x := by
  obtain ⟨a,ha⟩ := hp
  refine ⟨a,fun i k hik => ?_⟩
  have hi := abs_le.mp (M.intensity_change N hc h x (a i))
  have hk := abs_le.mp (M.intensity_change N hc h x (a k))
  rcases le_total 0 (M.intensity h x (a i) - M.intensity h x (a k)) with he|he
  · have hu := ha i k hik
    rw [abs_of_nonneg he] at hu
    exact le_trans (by linarith) (le_abs_self _)
  · have hu := ha i k hik
    rw [abs_of_nonpos he] at hu
    exact le_trans (by linarith) (neg_le_abs _)

def packEvent {I : Type*} (j : ℕ) (d : ℝ) (U : Graph n → I → Mark (Fin n)) (z : Sample n L) :=
  covered (M.Packed j d) (U z.2) z.1

theorem training_pack [DecidableEq L] (π : Grouping L (Fin j))
    (hl : M.Classes π (M.leftLaw 1).val) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ U : Graph k → Fin k → Mark (Fin k),
        1 - prob (M.joint k 1) (M.packEvent j r U) ≤ ε := by
  obtain ⟨r,hr,h⟩ := M.training_list π zero_lt_one hl
  refine ⟨r,hr,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := h ε hε
  filter_upwards [hm,eventually_ge_atTop (Fintype.card (Fin m → L))] with k hk hmk
  intro inst
  obtain ⟨V,hv⟩ := @hk inst
  let e := Fin.castLE hmk ∘ Fintype.equivFin (Fin m → L)
  have he : Function.Injective e := (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let Z : Mark (Fin k) := ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  refine ⟨fun g => Function.extend e (V g) (fun _ => Z),le_trans (sub_le_sub_left ?_ _) hv⟩
  apply prob_mono
  rintro z ⟨w,hw⟩
  refine ⟨e w,?_⟩
  have h := congrFun (Function.extend_comp he (V z.2) (fun _ => Z)) w
  simp only [Function.comp_apply] at h
  change M.Packed j r (Function.extend e (V z.2) (fun _ => Z) (e w)) z.1
  rw [h]
  exact M.pack_separated hw

end SBM
end Visibility

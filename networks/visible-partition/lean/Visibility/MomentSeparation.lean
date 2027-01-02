module
public import Visibility.ProbeReduction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def monomial (x : Fin k → L) := ∏ i, position (x i)

def Silent (D : Dual L) (f : C(Msg L,ℝ)) :=
  ∀ (k : ℕ) (x : Fin k → L), D (monomial x*f) = 0

def preserved (D : Dual L) : Subalgebra ℝ C(Msg L,ℝ) where
  carrier := {l | ∀ f, Silent D f → Silent D (l*f)}
  mul_mem' := by
    intro a b ha hb f hf
    rw [mul_assoc]
    exact ha _ (hb _ hf)
  one_mem' := fun f hf => by rw [one_mul]; exact hf
  zero_mem' := fun f _ k x => by simp
  add_mem' := by
    intro a b ha hb f hf k x
    rw [add_mul,mul_add,map_add,ha _ hf k x,hb _ hf k x,add_zero]
  algebraMap_mem' := by
    intro c f hf k x
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm,map_smul,hf k x,smul_zero]

theorem positions_separate (D : Dual L) : (preserved D).SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun he => h (Subtype.ext he))
  have hp : position i ∈ preserved D := by
    intro f hf k a
    have he : monomial (headLabel i a) = monomial a * position i := by
      rw [monomial,monomial,Fin.prod_univ_succ]
      simp only [headLabel,Fin.cons_zero,Fin.cons_succ];ring
    rw [← mul_assoc,← he]
    exact hf _ _
  exact ⟨position i,⟨position i,hp,rfl⟩,hi⟩

theorem vanishing (D : Dual L) (h : Silent D 1) : D = 0 := by
  have he (f : C(Msg L,ℝ)) (hf : f ∈ preserved D) : D f = 0 := by
    have hi := hf 1 h 0 Fin.elim0
    simpa only [monomial,Fintype.prod_empty,one_mul,mul_one] using hi
  apply ContinuousLinearMap.ext
  intro f
  change D f = 0
  by_contra hn
  have hp := abs_pos.mpr hn
  let ε := |D f|/(‖D‖+1)
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (preserved D) (positions_separate D) f ε hε
  have hi := D.le_opNorm (g.val-f)
  rw [map_sub,he g.val g.property,zero_sub,norm_neg,Real.norm_eq_abs] at hi
  have hl := (mul_le_mul_of_nonneg_left hg.le (norm_nonneg D))
  have hs : ε*(‖D‖+1) = |D f| := div_mul_cancel₀ _ (by positivity)
  linarith only [hs,hε,hi,hl]

theorem scalar_atom (hd : 0 < d) (hb : d ≤ b) (x : Fin k → L) :
    atom hd (fun _ => d) x = d • monomial x := by
  have hg : Box d b (fun _ : L => d) := fun _ => ⟨le_rfl,hb⟩
  ext u
  have he : linearTest (fun _ : L => d) u = d := by
    rw [linearTest,← Finset.mul_sum,u.property.2,mul_one]
  simp only [atom,ContinuousMap.coe_mk,ratio_eq hd hg,he,monomial,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.prod_apply,position]
  simp only [mul_div_cancel_left₀ _ hd.ne']

theorem radius_zero (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (h : radius D hd b r = 0) : D = 0 := by
  apply vanishing D
  intro k x
  have hg : Box d b (fun _ : L => d) := fun _ => ⟨le_rfl,hb⟩
  have he := (Finset.single_le_sum (f := fun y : Fin k → L => |D (atom hd (fun _ => d) y)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)).trans (sheet_peak D hd hb hr hg k)
  rw [h,zero_mul,scalar_atom hd hb,map_smul,smul_eq_mul] at he
  rw [mul_one]
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp he)).resolve_left hd.ne'

theorem separates (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) {μ ν : Law L}
    (h : radius (gap μ ν) hd b r = 0) : μ = ν := by
  apply Visibility.Star.ext_law
  intro f
  apply sub_eq_zero.mp
  change gap μ ν f = 0
  rw [radius_zero (gap μ ν) hd hb hr h]
  rfl

end ReplicaMetric
end Visibility

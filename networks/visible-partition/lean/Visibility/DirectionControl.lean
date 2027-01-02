module
public import Visibility.DirectionAngle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {F G : Hidden A → ℝ}

def Measured (M : Mother A) (F : Hidden A → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ R S, (F R-F S)^2 ≤ C*M.delta R S

theorem Measured.congr (hf : M.Measured F) (h : ∀ R, F R = G R) :
    M.Measured G := (funext h) ▸ hf

theorem Measured.scale (hf : M.Measured F) (a : ℝ) :
    M.Measured (fun R => a*F R) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨a^2*C+1,by positivity,fun R S => ?_⟩
  rw [← mul_sub,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (h R S) (sq_nonneg a),M.delta_nonneg R S]

theorem Measured.cancel (a : ℝ) (ha : a ≠ 0)
    (hf : M.Measured (fun R => a*F R)) : M.Measured F :=
  (hf.scale a⁻¹).congr fun _ => inv_mul_cancel_left₀ ha _

theorem Measured.sub (hf : M.Measured F) (hg : M.Measured G) :
    M.Measured (fun R => F R-G R) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,h'⟩ := hg
  refine ⟨2*(C+D),by positivity,fun R S => ?_⟩
  linarith only [h R S,h' R S,sq_nonneg (F R-F S+(G R-G S))]

theorem component_measured (M : Mother A) (k : ℕ) :
    M.Measured (fun R => M.component R (k+2)) :=
  ⟨2/M.pairMass (k+2),div_pos (by norm_num) (M.pair_pos k),fun R S => M.component_bound R S k⟩

def raw (M : Mother A) (i : A) :=
  M.prior.weight i * exp (-M.rate i) * M.w i^2

def interpolant (M : Mother A) (s : Finset A) (k : ℕ) (R : Hidden A) :=
  ∑ i, M.raw i*M.normalizedR R i*M.w i^k*∏ j ∈ s, (M.w i-M.w j)

theorem raw_pos (M : Mother A) (i : A) : 0 < M.raw i :=
  mul_pos (mul_pos (M.full i) (exp_pos _)) (pow_pos (M.pos i) _)

theorem interpolate_empty (M : Mother A) (k : ℕ) :
    M.Measured (M.interpolant ∅ k) := by
  refine ((M.component_measured k).scale (M.partition (k+2))).congr fun R => ?_
  rw [component_eq,expect,Finset.mul_sum,interpolant]
  apply Finset.sum_congr rfl
  intro i _
  simp only [posterior,score,Finset.prod_empty,mul_one,raw,pow_add]
  have := M.partition_pos (k+2)
  field_simp

end Mother
end Visibility

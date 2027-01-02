module
public import Visibility.DoubleContact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) (t : ℝ) {μ ν : Law L}

def w (a : L) := M.prior.weight a * Real.exp (-t * (M.degree a - 1))

theorem w_pos (a : L) : 0 < M.w t a := mul_pos (M.full _) (Real.exp_pos _)

/-- The two-leaf likelihood, including the unequal-degree compensator,
is a positive Gram matrix, even for an indefinite original kernel. -/
def gram : SBM L where
  prior := M.prior
  full := M.full
  kernel b c := ∑ a, M.w t a * M.kernel a b * M.kernel a c
  positive b c := by
    have : Nonempty L := M.inhabited
    exact Finset.sum_pos (fun a _ => mul_pos (mul_pos (M.w_pos _ _) (M.positive _ _))
      (M.positive _ _)) Finset.univ_nonempty
  symmetric b c := Finset.sum_congr rfl fun a _ => by ring

theorem gram_field (i : L) (v : Msg L) :
    (M.gram t).field i v = ∑ a, M.w t a * M.kernel a i * M.field a v := by
  simp only [gram,field,linearTest,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem gram_link (u v : Msg L) :
    (M.gram t).link u v = ∑ a, M.w t a * M.field a u * M.field a v := by
  simp only [link,gram_field,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show M.field a u = linearTest (M.kernel a) u from rfl,linearTest,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gram_ratio (h : Astra.Refines μ ν) (he : (M.gram t).SquareZero μ ν)
    {z y : Msg L} (H : Joined μ ν z y) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, M.field i y = r * M.field i z := by
  let G := M.gram t
  have hd := G.determinant_at h he H
  let r := G.link y z / G.link z z
  have hv : G.link y y - 2*r*G.link y z + r^2*G.link z z = 0 := by
    have hh := G.link_pos z z
    unfold r
    field_simp
    linarith
  have h0 : ∑ i, M.w t i * (M.field i y - r * M.field i z)^2 = 0 := by
    rw [← hv]
    unfold G
    simp only [M.gram_link,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hg (i) : M.field i y = r * M.field i z := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (M.w_pos t j).le (sq_nonneg _))).mp h0 i (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (M.w_pos t i).ne'))
  exact ⟨r,div_pos (G.link_pos _ _) (G.link_pos _ _),hg⟩

theorem gram_same (h : Astra.Refines μ ν) (he : (M.gram t).SquareZero μ ν)
    {a b : L} (hab : M.Same μ a b) : M.Same ν a b := by
  intro y hy
  obtain ⟨z,hz,H⟩ := common_contact h hy
  obtain ⟨r,_,hg⟩ := M.gram_ratio t h he H
  rw [hg a,hg b,hab z hz]

def single (u : Msg L) : Children L 1 := fun _ => u

theorem gram_factor (u v : Msg L) :
    (M.gram t).link u v = M.mass t (single u) * M.link (M.root t (single u)) v := by
  rw [M.gram_link,link,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,M.root_weight]
  simp [star,w,single]

theorem gram_probe (hm : M.HasPrior μ) (u : Msg L) :
    (M.gram t).probe μ u = Λ (M.mass t (single u)) +
      M.test t (M.probe μ) (single u) +
      (M.mass t (single u) * Real.log (M.mass t (single u))) *
        (linearTest M.degree (M.root t (single u)) - 1) := by
  let m := M.mass t (single u)
  let x := M.root t (single u)
  have h₀ : Integrable (fun _ : Msg L => Λ m) μ.toMeasure := integrable_const _
  have h₁ : Integrable (fun v => m * Λ (M.link x v)) μ.toMeasure :=
    (compact_int (M.log_link_cont x)).const_mul _
  have h₂ : Integrable (fun v => m*Real.log m * (M.link x v - 1)) μ.toMeasure :=
    (compact_int ((M.link_cont_right _).sub continuous_const)).const_mul _
  unfold probe test
  simp only [M.gram_factor,Λ_mul (M.mass_pos _ _) (M.link_pos _ _)]
  have h₃ : Integrable (fun v => Λ m + m * Λ (M.link x v)) μ.toMeasure := h₀.add h₁
  rw [integral_add h₃ h₂,integral_add h₀ h₁,integral_const_mul,integral_const_mul,
    integral_sub (compact_int (M.link_cont_right _)) (integrable_const _),M.link_mean hm]
  simp [m,x]

theorem gram_gap (hm : M.HasPrior μ) (hn : M.HasPrior ν) (u : Msg L) :
    (M.gram t).probe ν u - (M.gram t).probe μ u =
      M.test t (fun v => M.probe ν v - M.probe μ v) (single u) := by
  rw [M.gram_probe t hm,M.gram_probe t hn]
  simp only [test,mul_sub]
  ring

end SBM
end Visibility

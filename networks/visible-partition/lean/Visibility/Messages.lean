module
public import Visibility.Quotient
public import Astra.PoissonMoment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open MeasureTheory Real

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {k : ℕ} {μ : Law L}

/-- The barycentre is the actual prior, including the unequal-degree case. -/
def HasPrior (μ : Law L) : Prop :=
  ∀ a, ∫ u, u.val a ∂μ.toMeasure = M.prior.weight a

def centre : Msg L := ⟨M.prior.weight,M.prior.nonneg,M.prior.total⟩

def blind : Law L := ⟨Measure.dirac M.centre,inferInstance⟩

theorem blind_prior : M.HasPrior M.blind := by
  intro a
  change (∫ u : Msg L, u.val a ∂Measure.dirac M.centre) = _
  rw [integral_dirac]
  rfl

def field (a : L) (v : Msg L) := linearTest (M.kernel a) v
def link (u v : Msg L) := ∑ a, u.val a * M.field a v

theorem field_cont (a : L) : Continuous (M.field a) := linear_cont _

theorem link_cont : Continuous (fun z : Msg L × Msg L => M.link z.1 z.2) :=
  continuous_finsetSum _ fun a _ =>
    ((coord_cont a).comp continuous_fst).mul ((M.field_cont a).comp continuous_snd)

theorem some_pos (u : Msg L) : ∃ a, 0 < u.val a := by
  by_contra! h
  have he := Finset.sum_nonpos (s := Finset.univ) (fun a _ => h a)
  rw [u.property.2] at he
  exact zero_lt_one.not_ge he

theorem field_pos (a : L) (v : Msg L) : 0 < M.field a v := by
  obtain ⟨b,hb⟩ := some_pos v
  exact Finset.sum_pos' (fun i _ => mul_nonneg (M.positive _ _).le (v.property.1 i))
    ⟨b, Finset.mem_univ _, mul_pos (M.positive _ _) hb⟩

theorem link_pos (u v : Msg L) : 0 < M.link u v := by
  obtain ⟨a,ha⟩ := some_pos u
  exact Finset.sum_pos' (fun i _ => mul_nonneg (u.property.1 i) (M.field_pos _ _).le)
    ⟨a, Finset.mem_univ _, mul_pos ha (M.field_pos _ _)⟩

theorem linear_mean (hm : M.HasPrior μ) (c : L → ℝ) :
    ∫ v, linearTest c v ∂μ.toMeasure = linearTest c M.centre := by
  unfold linearTest
  rw [integral_finsetSum _ (f := fun a (v : Msg L) => c a * v.val a)
    (fun a _ => (compact_int (coord_cont _)).const_mul _)]
  simp only [integral_const_mul,hm _,centre]

theorem field_mean (hm : M.HasPrior μ) (a : L) :
    ∫ v, M.field a v ∂μ.toMeasure = M.degree a := by
  unfold field
  rw [M.linear_mean hm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Conditional likelihood of a Poisson star. The exponential compensator
depends on the root type. -/
def star (t : ℝ) (a : L) (v : Children L k) :=
  M.prior.weight a * exp (-t * (M.degree a - 1)) * ∏ i, M.field a (v i)

def mass (t : ℝ) (v : Children L k) := ∑ a, M.star t a v

theorem star_cont (t : ℝ) (a : L) : Continuous (M.star (k := k) t a) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (M.field_cont a).comp (continuous_apply i))

theorem star_pos (t : ℝ) (a : L) (v : Children L k) : 0 < M.star t a v :=
  mul_pos (mul_pos (M.full _) (exp_pos _)) (Finset.prod_pos fun _ _ => M.field_pos _ _)

theorem mass_cont (t : ℝ) : Continuous (M.mass (k := k) t) :=
  continuous_finsetSum _ fun a _ => M.star_cont t a

theorem mass_pos (t : ℝ) (v : Children L k) : 0 < M.mass t v := by
  have : Nonempty L := M.inhabited
  exact Finset.sum_pos (fun _ _ => M.star_pos _ _ _) Finset.univ_nonempty

def root (t : ℝ) (v : Children L k) : Msg L :=
  ⟨fun a => M.star t a v / M.mass t v,
    fun _ => (div_pos (M.star_pos _ _ _) (M.mass_pos _ _)).le, by
      rw [← Finset.sum_div]
      exact div_self (M.mass_pos t v).ne'⟩

theorem root_cont (t : ℝ) : Continuous (M.root (k := k) t) :=
  Continuous.subtype_mk (continuous_pi fun a => (M.star_cont t a).div
    (M.mass_cont t) fun v => (M.mass_pos t v).ne') _

theorem root_weight (t : ℝ) (v : Children L k) (a : L) :
    M.mass t v * (M.root t v).val a = M.star t a v :=
  mul_div_cancel₀ _ (M.mass_pos t v).ne'

theorem star_moment (hm : M.HasPrior μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ v => M.star t a v) (M.prior.weight a) := by
  have h := (Moment.product μ t (M.field_cont a)).scale
    (M.prior.weight a * exp (-t*(M.degree a-1)))
  rw [M.field_mean hm, mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one] at h
  simpa only [star,neg_mul] using h

theorem mass_moment (hm : M.HasPrior μ) (t : ℝ) :
    Moment μ t (fun _ v => M.mass t v) 1 := by
  have h := Moment.total (fun a => M.star_moment hm t a)
  rw [M.prior.total] at h
  exact h

end SBM
end Visibility

module
public import Visibility.CensusRisk

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def line (g h : L → ℝ) (s : ℝ) (a : L) := g a + s*h a

def price (g : L → ℝ) : C(Msg L,ℝ) := ⟨linearTest g,linear_cont g⟩

def reciprocal (hd : 0 < d) (g : L → ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => (max (d/2) (linearTest g u))⁻¹,
    (continuous_const.max (linear_cont g)).inv₀ fun _ =>
      (lt_of_lt_of_le (half_pos hd) (le_max_left _ _)).ne'⟩

theorem line_price (g h : L → ℝ) (s : ℝ) :
    price (line g h s) = price g + s • price h := by
  ext u
  change (∑ i, (g i+s*h i)*u.val i) =
    (∑ i, g i*u.val i)+s*∑ i, h i*u.val i
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

theorem price_deriv (g h : L → ℝ) (s : ℝ) :
    HasDerivAt (fun t => price (line g h t)) (price h) s := by
  simp only [line_price]
  simpa using ((hasDerivAt_id' s).smul_const (price h)).const_add (price g)

theorem continuous_reciprocal (hd : 0 < d) (g h : L → ℝ) :
    Continuous fun s => reciprocal hd (line g h s) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × Msg L =>
    (max (d/2) (∑ i, (g i+z.1*h i)*z.2.val i))⁻¹)
  apply Continuous.inv₀ _ (fun _ => (lt_of_lt_of_le (half_pos hd) (le_max_left _ _)).ne')
  apply Continuous.max continuous_const
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.add (continuous_fst.mul continuous_const)).mul ((coord_cont i).comp continuous_snd)

theorem price_inverse (hd : 0 < d) (hg : ∀ i, d/2 ≤ g i) :
    price g * reciprocal hd g = 1 := by
  ext u
  have hx : d/2 ≤ linearTest g u := by
    calc
      d/2 = ∑ i, (d/2) * u.val i := by rw [← Finset.mul_sum,u.property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i) (u.property.1 _)
  change linearTest g u * (max (d/2) (linearTest g u))⁻¹ = 1
  rw [max_eq_right hx,mul_inv_cancel₀ ((half_pos hd).trans_le hx).ne']

theorem reciprocal_deriv (hd : 0 < d) (g h : L → ℝ) (s : ℝ) (hg : Box d b (line g h s)) :
    HasDerivAt (fun t => reciprocal hd (line g h t))
      (-(price h * reciprocal hd (line g h s) * reciprocal hd (line g h s))) s := by
  let P := fun x => price (line g h x)
  let V := fun x => reciprocal hd (line g h x)
  have hr : ∀ᶠ z : ℝ in 𝓝 0, ∀ a, d/2 ≤ line g h (s+z) a := by
    apply eventually_all.mpr
    intro a
    have he : Continuous (fun z => line g h (s+z) a) := by unfold line; fun_prop
    exact he.continuousAt.eventually_const_le
      (show d/2 < line g h (s+0) a by simpa using (half_lt_self hd).trans_le (hg a).1)
  have hs : P s * V s = 1 := price_inverse hd (fun i => (half_le_self hd.le).trans (hg i).1)
  have hv : Tendsto (fun z => V (s+z)) (𝓝[≠] 0) (𝓝 (V s)) := by
    have hc := (continuous_reciprocal hd g h).comp ((continuous_const (y := s)).add continuous_id')
    simpa only [V,Function.comp_def,Pi.add_apply,add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((tendsto_const_nhds (x := price h * V s) |>.mul hv).neg).congr' ?_
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
  have h₁ : P (s+z)*V (s+z) = 1 := price_inverse hd hz
  have h₂ : P (s+z)-P s = z • price h := by
    unfold P; rw [line_price,line_price,add_smul];abel
  have h₃ : V (s+z)-V s = z • (-(price h*V s*V (s+z))) := by
    calc
      _ = -((P (s+z)-P s)*V s*V (s+z)) := by
        linear_combination V s * h₁ - V (s+z) * hs
      _ = _ := by rw [h₂,smul_mul_assoc,smul_mul_assoc,smul_neg]
  change -(price h*V s*V (s+z)) = z⁻¹ • (V (s+z)-V s)
  rw [h₃,inv_smul_smul₀ (show z ≠ 0 from hz')]

end ReplicaMetric
end Visibility

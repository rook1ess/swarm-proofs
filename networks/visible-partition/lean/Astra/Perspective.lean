module

public import Astra.Flow

@[expose] public section
noncomputable section
namespace Astra

def Λ (x : ℝ) := x * Real.log x - x + 1

theorem deriv_Λ {x : ℝ} (hx : 0 < x) : HasDerivAt Λ (Real.log x) x := by
  have hd := hasDerivAt_id' x
  convert ((hd.mul (hd.log hx.ne')).sub hd).add_const 1 using 1 <;> try rfl
  field_simp
  ring

namespace Binary

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {p q : ℝ → Obs I → ℝ} {t : ℝ}

def perspective (f : ℝ → ℝ) (p q : Obs I → ℝ) :=
  ∑ g, p g * f (q g / p g)

def remainder (f df : ℝ → ℝ) (x y : ℝ) := f x - f y - df y * (x-y)

def dissipation (f df : ℝ → ℝ) (p q : Obs I → ℝ) (t : ℝ) :=
  (∑ g, ∑ i : I, if g i then 0 else p (toggle i g) *
    remainder f df (q (toggle i g) / p (toggle i g)) (q g / p g)) / t

theorem deriv_cell {a b : ℝ → ℝ} {da db : ℝ} {f : ℝ → ℝ} {d : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (h : 0 < a t) (hf : HasDerivAt f d (b t / a t)) :
    HasDerivAt (fun s => a s * f (b s / a s))
      (da * (f (b t / a t) - b t / a t * d) + db * d) t := by
  convert ha.mul (hf.comp t (hb.fun_div ha h.ne')) using 1 <;> try rfl
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The same edge-flip formula covers output KL and squared posterior means. -/
theorem deriv_perspective (hp : Evolves p t) (hq : Evolves q t)
    (h : ∀ g, 0 < p t g) (f df : ℝ → ℝ)
    (hf : ∀ g, HasDerivAt f (df (q t g / p t g)) (q t g / p t g)) :
    HasDerivAt (fun s => perspective f (p s) (q s))
      (dissipation f df (p t) (q t) t) t := by
  let z := fun g => q t g / p t g
  let a := fun g => f (z g) - z g * df (z g)
  let b := fun g => df (z g)
  have hd : HasDerivAt (fun s => perspective f (p s) (q s))
      (∑ g, (velocity (p t) t g * a g + velocity (q t) t g * b g)) t :=
    HasDerivAt.fun_sum (A := fun g s => p s g * f (q s g / p s g))
      (fun g _ => deriv_cell (hp g) (hq g) (h g) (hf g))
  convert hd using 1
  rw [Finset.sum_add_distrib, sum_velocity, sum_velocity, ← add_div]
  unfold dissipation
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  cases he : g i
  · have heq : q t (toggle i g) = p t (toggle i g) * z (toggle i g) :=
      (mul_div_cancel₀ _ (h _).ne').symm
    change (if false then 0 else p t (toggle i g) * remainder f df (z (toggle i g)) (z g)) =
      (if false then 0 else p t (toggle i g) * (a (toggle i g) - a g)) +
      (if false then 0 else q t (toggle i g) * (b (toggle i g) - b g))
    rw [heq]
    simp only [Bool.false_eq_true, ↓reduceIte, a, b, remainder]
    ring
  · simp

def squareCost (p q : Obs I → ℝ) := perspective (fun x => x ^ 2) p q

def squareRate (p q : Obs I → ℝ) (t : ℝ) :=
  (∑ g : Obs I, ∑ i : I, if g i then 0 else p (toggle i g) *
    (q (toggle i g) / p (toggle i g) - q g / p g) ^ 2) / t

theorem deriv_square (hp : Evolves p t) (hq : Evolves q t)
    (h : ∀ g, 0 < p t g) :
    HasDerivAt (fun s => squareCost (p s) (q s))
      (squareRate (p t) (q t) t) t := by
  unfold squareRate
  have hf (x : ℝ) : HasDerivAt (fun z => z ^ 2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have he (x y : ℝ) : remainder (fun z => z ^ 2) (fun z => 2*z) x y = (x-y)^2 := by
    unfold remainder; ring
  simpa only [squareCost, dissipation, he] using
    deriv_perspective hp hq h (fun z => z^2) (fun z => 2*z) (fun _ => hf _)

theorem slope_mono {a b : ℝ} {f df : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (h : ∀ t ∈ Set.Ioo a b, 0 ≤ df t) : f a ≤ f b := by
  rcases hab.eq_or_lt with he | hl
  · rw [he]
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f df hl
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  have hh := h c hc
  rw [hc', le_div_iff₀ (sub_pos.mpr hl), zero_mul] at hh
  exact sub_nonneg.mp hh

theorem square_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : ∀ s ∈ Set.Icc a b, Evolves p s) (hq : ∀ s ∈ Set.Icc a b, Evolves q s)
    (h : ∀ s ∈ Set.Icc a b, ∀ g, 0 < p s g) :
    squareCost (p a) (q a) ≤ squareCost (p b) (q b) := by
  apply slope_mono (f := fun s => squareCost (p s) (q s))
    (df := fun s => squareRate (p s) (q s) s)
    hab (fun s hs => deriv_square (p := p) (q := q) (hp s hs) (hq s hs) (h s hs))
  intro c hc
  unfold squareRate
  apply div_nonneg _ (ha.trans hc.1).le
  apply Finset.sum_nonneg
  intro g _
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact mul_nonneg (h c (Set.Ioo_subset_Icc_self hc) _).le (sq_nonneg _)

def kl (p q : Obs I → ℝ) := perspective Λ q p

theorem Λ_remainder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    remainder Λ Real.log x y = y * Λ (x/y) := by
  simp only [remainder, Λ, Real.log_div hx.ne' hy.ne']
  field_simp
  ring

theorem deriv_kl (hp : Evolves p t) (hq : Evolves q t)
    (h : ∀ g, 0 < p t g) (k : ∀ g, 0 < q t g) :
    HasDerivAt (fun s => kl (p s) (q s))
      (dissipation Λ Real.log (q t) (p t) t) t :=
  deriv_perspective hq hp k _ _ fun g => deriv_Λ (div_pos (h g) (k g))

end Binary
end Astra

module

public import Astra.Perspective

@[expose] public section
noncomputable section
namespace Astra.Binary

open FiniteLaw

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
variable (m : FiniteLaw X) (w : X → I → ℝ)

def kernel (t : ℝ) (x : X) := trial (w x) t
def obsLaw (t : ℝ) := m.output (kernel w t)
def mass (t : ℝ) := (obsLaw m w t).weight
def post (t : ℝ) := m.posterior (kernel w t)

variable {w} {t : ℝ}

theorem mass_pos (h : ∀ x, Valid (w x) t) (g : Obs I) : 0 < mass m w t g :=
  m.expect_pos fun x => trial_pos (h x) g

theorem mass_eq : mass m w = lift m w (fun _ => 1) := by
  funext t g
  simp only [mass, obsLaw, output, kernel, lift, one_mul]

theorem mass_evolves (ht : 0 < t) (h : ∀ x, Valid (w x) t) : Evolves (mass m w) t := by
  rw [mass_eq]
  exact lift_evolves m _ ht h

theorem weighted_post (f : X → ℝ) (g : Obs I) :
    mass m w t g * (post m w t g).expect f = lift m w f t g := by
  simp only [mass, post, obsLaw, expect, Finset.mul_sum, ← mul_assoc, bayes]
  unfold lift expect kernel
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem post_ratio (f : X → ℝ) (h : ∀ x, Valid (w x) t) (g : Obs I) :
    (post m w t g).expect f = lift m w f t g / mass m w t g := by
  rw [eq_div_iff (mass_pos m h g).ne', mul_comm, weighted_post]

def predictionPower (m : FiniteLaw X) (w : X → I → ℝ) (f : X → ℝ) (t : ℝ) :=
  (obsLaw m w t).expect (fun g => (post m w t g).expect f ^ 2)

theorem power_eq (f : X → ℝ) (h : ∀ x, Valid (w x) t) :
    predictionPower m w f t = squareCost (mass m w t) (lift m w f t) := by
  simp only [predictionPower, post_ratio m f h]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem valid_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x, Valid (w x) b) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ∀ x, Valid (w x) u := by
  intro x i
  have hp := pos_of_mul_pos_right (hw x i).1 hb.le
  exact ⟨mul_pos (ha.trans_le hu.1) hp,
    (mul_le_mul_of_nonneg_right hu.2 hp.le).trans_lt (hw x i).2⟩

theorem power_mono (f : X → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ x, Valid (w x) b) :
    predictionPower m w f a ≤ predictionPower m w f b := by
  have hv := fun {u} (hu : u ∈ Set.Icc a b) => valid_interval ha (ha.trans_le hab) hw hu
  rw [power_eq m f (hv (Set.left_mem_Icc.mpr hab)), power_eq m f hw]
  exact square_mono ha hab
    (fun _ hs => mass_evolves m (ha.trans_le hs.1) (hv hs))
    (fun _ hs => lift_evolves m f (ha.trans_le hs.1) (hv hs))
    (fun _ hs => mass_pos m (hv hs))

def nullMass (I : Type*) [Fintype I] [DecidableEq I] (t : ℝ) :=
  (trial (fun _ : I => 1) t).weight

def divergence (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) :=
  kl (mass m w t) (nullMass I t)

theorem null_valid (I : Type*) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Valid (fun _ : I => (1 : ℝ)) t := by
  intro i
  simpa using ht

theorem null_pos (ht : t ∈ Set.Ioo (0 : ℝ) 1) (g : Obs I) :
    0 < nullMass I t g := trial_pos (null_valid I ht) g

theorem trial_odds {u : I → ℝ} (hu : Valid u t) (g : Obs I) (i : I) (hg : g i = false) :
    (trial u t).weight (toggle i g) = (trial u t).weight g * (t * u i / (1-t*u i)) := by
  rw [trial_toggle, hg]
  change _ = (∏ j, (coin (t*u j)).weight (g j)) * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hg, mul_assoc]
  simp only [coin, clip_eq (hu i).1.le (hu i).2.le, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    mul_div_cancel₀ _ (sub_pos.mpr (hu i).2).ne']

theorem null_odds (ht : t ∈ Set.Ioo (0 : ℝ) 1) (g : Obs I) (i : I) (hg : g i = false) :
    nullMass I t (toggle i g) = nullMass I t g * (t / (1-t)) := by
  simpa only [mul_one, nullMass] using trial_odds (null_valid I ht) g i hg

def oddsRatio (t z : ℝ) := (1-t)*z/(1-t*z)

def predict (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) (g : Obs I) (i : I) :=
  (post m w t g).expect (fun x => oddsRatio t (w x i))

theorem mass_odds (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ x, Valid (w x) t)
    (g : Obs I) (i : I) (hg : g i = false) :
    mass m w t (toggle i g) = mass m w t g * (t / (1-t)) * predict m w t g i := by
  unfold predict
  rw [mul_right_comm, weighted_post]
  change m.expect (fun x => (trial (w x) t).weight (toggle i g)) = _
  unfold lift
  rw [← expect_mul_right]
  apply expect_congr
  intro x
  rw [trial_odds (hw x) g i hg]
  have h := (sub_pos.mpr ht.2).ne'
  unfold oddsRatio
  field_simp

def edgeRate (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) (g : Obs I) (i : I) :=
  if g i then 0 else Λ (predict m w t g i) / (1-t)

def gradient (m : FiniteLaw X) (w : X → I → ℝ) (t : ℝ) :=
  (obsLaw m w t).expect (fun g => ∑ i, edgeRate m w t g i)

theorem dissipate_eq (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ x, Valid (w x) t) :
    dissipation Λ Real.log (nullMass I t) (mass m w t) t = gradient m w t := by
  unfold dissipation gradient expect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hg : g i
  · have hp := mass_pos m hw g
    have hq := null_pos ht g
    simp only [edgeRate, hg, Bool.false_eq_true, ↓reduceIte]
    rw [Λ_remainder (div_pos (mass_pos m hw _) (null_pos ht _)) (div_pos hp hq),
      mass_odds m ht hw g i hg, null_odds ht g i hg]
    have he : mass m w t g * (t / (1 - t)) * predict m w t g i /
        (nullMass I t g * (t / (1 - t))) / (mass m w t g / nullMass I t g) =
        predict m w t g i := by
      have h := ht.1
      have h' := sub_pos.mpr ht.2
      field_simp
    rw [he]
    change _ = mass m w t g * _
    have h := ht.1
    field_simp
  · simp [edgeRate, hg]

theorem divergence_deriv (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ x, Valid (w x) t) :
    HasDerivAt (divergence m w) (gradient m w t) t := by
  rw [← dissipate_eq m ht hw]
  exact deriv_kl (mass_evolves m ht.1 hw) (trial_evolves ht.1 (null_valid I ht))
    (mass_pos m hw) (null_pos ht)

end Astra.Binary

module
public import Visibility.RateSwap

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Sequences of networks in which every error of the recursion is negligible against
the hidden mean square. Products of linear functionals are negligible as well.
-/
namespace Inside
open MeasureTheory SBM Leaf Visibility.Star ReplicaMetric Pin Grow MarkFlow
universe u v
variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  {M : SBM L} {π : Grouping L C} {d b ρ K T : ℝ} {a : Law L}

/-- A sequence of growing networks with coarse channels and thin layers of noisy labels. -/
structure Chain (π : Grouping L C) (s : ℝ) where
  N : ℕ → ℕ
  pos : ∀ i, 0 < N i
  large : Tendsto N atTop atTop
  Y : ℕ → Type v
  [fin : ∀ i, Fintype (Y i)]
  W : ∀ i, Side L (Y i)
  coarse : ∀ i, (W i).Coarse π
  δ : ℕ → ℝ
  thin : ∀ i, δ i ∈ Set.Ioo (0:ℝ) 1
  t : ℕ → ℝ
  range : ∀ i, t i ∈ Set.Ioc (0:ℝ) s

attribute [instance] Chain.fin

namespace Chain
variable {s : ℝ} (c : Chain.{u,v} π s) (M)

/-- All data of one network. -/
def V (i : ℕ) : Side L (c.Y i × (L ⊕ Unit)) := (c.W i).append (gate (noisy : Side L L) (c.thin i))

/-- The mean over the data of one network. -/
def mean (i : ℕ) (F : FiniteLaw (Labels (c.N i+1) L) → ℝ) : ℝ :=
  (c.V i).fullEval M (n := c.N i+1) (c.t i) F

def A (i : ℕ) : ℝ := c.mean M i fun P => inner₂ M π (emp P)

omit [Fintype C] [DecidableEq C] in
theorem mean_mono (i : ℕ) {F G : FiniteLaw (Labels (c.N i+1) L) → ℝ} (h : ∀ P, F P ≤ G P) :
    c.mean M i F ≤ c.mean M i G := (c.V i).full_mono M (c.t i) h

omit [Fintype C] [DecidableEq C] in
theorem mean_add (i : ℕ) (F G : FiniteLaw (Labels (c.N i+1) L) → ℝ) :
    c.mean M i (fun P => F P+G P) = c.mean M i F+c.mean M i G := (c.V i).full_add M (c.t i) F G

omit [Fintype C] [DecidableEq C] in
theorem mean_mul (i : ℕ) (r : ℝ) (F : FiniteLaw (Labels (c.N i+1) L) → ℝ) :
    c.mean M i (fun P => r*F P) = r*c.mean M i F := (c.V i).full_mul M (c.t i) r F

omit [Fintype C] [DecidableEq C] in
theorem mean_const (i : ℕ) (r : ℝ) : c.mean M i (fun _ => r) = r :=
  (c.V i).full_const M (n := c.N i+1) (c.t i) r

omit [Fintype C] [DecidableEq C] in
theorem mean_close (i : ℕ) {F G H : FiniteLaw (Labels (c.N i+1) L) → ℝ}
    (h : ∀ P, |F P-G P| ≤ H P) : |c.mean M i F-c.mean M i G| ≤ c.mean M i H :=
  full_close (c.V i) (c.t i) h

omit [Fintype C] [DecidableEq C] in
theorem mean_abs (i : ℕ) {F H : FiniteLaw (Labels (c.N i+1) L) → ℝ}
    (h : ∀ P, |F P| ≤ H P) : |c.mean M i F| ≤ c.mean M i H := by
  have hh := c.mean_close M i (F := F) (G := fun _ => 0) (H := H) fun P => by rw [sub_zero];exact h P
  rwa [c.mean_const,sub_zero] at hh

omit [Fintype C] [DecidableEq C] in
theorem mean_sum {I : Type*} (S : Finset I) (i : ℕ)
    (F : I → FiniteLaw (Labels (c.N i+1) L) → ℝ) :
    c.mean M i (fun P => ∑ j ∈ S, F j P) = ∑ j ∈ S, c.mean M i (F j) := by
  unfold mean Side.fullEval condition
  simp only [expect_sum]

/-- All errors are negligible. -/
structure Tight (a : Law L) : Prop where
  positive : ∀ i, 0 < c.A M i
  size : Negl (c.A M) fun i => 1/(c.N i:ℝ)
  dep : Negl (c.A M) fun i => (c.V i).meanDependence M (c.t i) (c.N i+1)
  layer : Negl (c.A M) c.δ
  second : Negl (c.A M) fun i => c.mean M i fun P => inner₂ M π (emp P)^2
  law : ∀ g : C(Msg L,ℝ), Negl (c.A M) fun i => c.mean M i fun P => inner₂ M π (emp P)*
    |∫ u, g (blur M π u) ∂(emp P).toMeasure-∫ u, g u ∂a.toMeasure|

/-- The mean of a product of two linear functionals. -/
def prod (χ ψ : L → C(Msg L,ℝ)) (i : ℕ) : ℝ := c.mean M i fun P =>
  (∫ u, lin M π χ u ∂(emp P).toMeasure)*∫ u, lin M π ψ u ∂(emp P).toMeasure

variable {M} {c}

theorem Tight.nonneg (h : c.Tight M a) (i : ℕ) : 0 ≤ c.A M i := (h.positive i).le

theorem Tight.gap (h : c.Tight M a) (G : Finset C(Msg L,ℝ)) : Negl (c.A M) fun i =>
    c.mean M i fun P => inner₂ M π (emp P)*lawGap M π a G (emp P) := by
  have hs (i : ℕ) : (c.mean M i fun P => inner₂ M π (emp P)*lawGap M π a G (emp P)) =
      ∑ g ∈ G, c.mean M i fun P => inner₂ M π (emp P)*
        |∫ u, g (blur M π u) ∂(emp P).toMeasure-∫ u, g u ∂a.toMeasure| := by
    rw [← c.mean_sum]
    unfold lawGap
    simp only [Finset.mul_sum]
  simp only [hs]
  exact Negl.sum h.nonneg G fun g _ => h.law g

omit [DecidableEq L] [Nonempty L] in
theorem lin_integral (hK : 0 ≤ K) {χ : L → C(Msg L,ℝ)} (hχ : ∀ e, Soft K (χ e)) (μ : Law L) :
    |∫ u, lin M π χ u ∂μ.toMeasure| ≤ K*inner M π μ := by
  have h := rough_integral (M := M) (π := π) μ (lin M π χ).continuous (r := K) (s := 0)
    (fun v => by simpa using lin_abs hK hχ v)
  rwa [zero_mul,add_zero] at h

/-- One step of the recursion for products of linear functionals. -/
theorem Tight.lin_step (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (hs : 0 < s) (hK : 0 ≤ K) {ψ χ : L → C(Msg L,ℝ)} (hψ : ∀ e, Soft K (ψ e))
    (hχ : ∀ e, Soft K (χ e)) :
    Negl (c.A M) fun i => c.prod M χ ψ i-c.t i*c.prod M χ (next M π a ψ) i := by
  let Z := fun i => c.mean M i fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
    ∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure
  have h₁ : Negl (c.A M) fun i => c.prod M χ ψ i-c.t i*Z i := by
    apply Negl.close
    intro ε hε
    obtain ⟨B,hB,hn⟩ := lin_recur.{u,v} he hM hs hK hε
    refine ⟨fun i => B*(1/(c.N i:ℝ)+(c.V i).meanDependence M (c.t i) (c.N i+1)+c.δ i+
      c.mean M i fun P => inner₂ M π (emp P)^2),
      (((h.size.add h.dep).add h.layer).add h.second).scale B,?_⟩
    filter_upwards [c.large.eventually hn] with i hi
    have : NeZero (c.N i) := ⟨(c.pos i).ne'⟩
    exact (hi (c.t i) (c.range i) (c.W i) (c.δ i) (c.thin i) ψ χ (c.coarse i) hψ hχ).trans
      (add_le_add le_rfl (le_abs_self _))
  have h₂ : Negl (c.A M) fun i => Z i-c.prod M χ (next M π a ψ) i := by
    apply Negl.close
    intro ε hε
    obtain ⟨G,hG⟩ := lin_swap (π := π) hM hK a hψ (η := ε/(K+1)) (by positivity)
    refine ⟨fun i => K*c.mean M i fun P => inner₂ M π (emp P)*lawGap M π a G (emp P),
      (h.gap G).scale K,Eventually.of_forall fun i => ?_⟩
    have h₃ := c.mean_close M i
      (F := fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
        ∫ u, linMean M π ψ (emp P) u ∂(emp P).toMeasure)
      (G := fun P => (∫ u, lin M π χ u ∂(emp P).toMeasure)*
        ∫ u, lin M π (next M π a ψ) u ∂(emp P).toMeasure)
      (H := fun P => K*(ε/(K+1))*inner₂ M π (emp P)+
        K*(inner₂ M π (emp P)*lawGap M π a G (emp P))) fun P => by
        have hm := inner_nonneg M π (emp P)
        have hg := lawGap_nonneg (M := M) (π := π) a G (emp P)
        rw [← mul_sub,abs_mul]
        refine (mul_le_mul (lin_integral hK hχ (emp P)) (hG (emp P)) (abs_nonneg _)
          (by positivity)).trans ?_
        have h₄ := mul_le_mul_of_nonneg_right (inner_sq M π (emp P))
          (by positivity : 0 ≤ K*(ε/(K+1)+lawGap M π a G (emp P)))
        linarith
    rw [c.mean_add,c.mean_mul,c.mean_mul] at h₃
    apply h₃.trans
    apply add_le_add _ (le_abs_self _)
    apply mul_le_mul_of_nonneg_right _ (h.nonneg i)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hε,hK]
  have h₃ := h₁.add (h₂.times (u := c.t) (B := s) fun i => by
    rw [abs_of_pos (c.range i).1]
    exact (c.range i).2)
  have he' : (fun i => c.prod M χ ψ i-c.t i*c.prod M χ (next M π a ψ) i) = fun i =>
      c.prod M χ ψ i-c.t i*Z i+c.t i*(Z i-c.prod M χ (next M π a ψ) i) := by
    funext i
    ring
  rw [he']
  exact h₃

omit [DecidableEq L] [Nonempty L] in
theorem soft_iterate (hM : Margins M d b ρ) (a : Law L) (hK : 0 ≤ K) {ψ : L → C(Msg L,ℝ)}
    (hψ : ∀ e, Soft K (ψ e)) (m : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ e, Soft K' ((next M π a)^[m] ψ e) := by
  have hb : 0 < b := hM.low.trans_le hM.order
  have hd := hM.low
  induction m with
  | zero => exact ⟨K,hK,hψ⟩
  | succ m ih =>
    obtain ⟨K',hK',h⟩ := ih
    refine ⟨(2*b+4*b^2/d)*K',by positivity,fun e => ?_⟩
    rw [Function.iterate_succ_apply']
    exact next_soft (π := π) hM.low hM.kernel hK' a h e

omit [DecidableEq L] [Nonempty L] in
theorem Soft.mono {K K' : ℝ} {f : Msg L → ℝ} (h : Soft K f) (hk : K ≤ K') : Soft K' f :=
  ⟨fun u => (h.1 u).trans hk,fun u v => (h.2 u v).trans
    (mul_le_mul_of_nonneg_right hk (dist_nonneg' u v))⟩

theorem Tight.lin_iterate (h : c.Tight M a) (he : M.Equitable π) (hM : Margins M d b ρ)
    (hs : 0 < s) (hK : 0 ≤ K) {ψ χ : L → C(Msg L,ℝ)} (hψ : ∀ e, Soft K (ψ e))
    (hχ : ∀ e, Soft K (χ e)) (m : ℕ) : Negl (c.A M) fun i =>
      c.prod M χ ψ i-c.t i^m*c.prod M χ ((next M π a)^[m] ψ) i := by
  induction m with
  | zero => simpa using Negl.zero h.nonneg
  | succ m ih =>
    obtain ⟨K',hK',hm⟩ := soft_iterate (π := π) hM a hK hψ m
    have h₁ := h.lin_step he hM hs (le_max_of_le_left hK) (K := max K K')
      (fun e => Soft.mono (hm e) (le_max_right _ _)) (fun e => Soft.mono (hχ e) (le_max_left _ _))
    have h₂ := ih.add (h₁.times (u := fun i => c.t i^m) (B := s^m) fun i => by
      rw [abs_of_nonneg (pow_nonneg (c.range i).1.le m)]
      exact pow_le_pow_left₀ (c.range i).1.le (c.range i).2 m)
    have he' : (fun i => c.prod M χ ψ i-c.t i^(m+1)*c.prod M χ ((next M π a)^[m+1] ψ) i) =
        fun i => c.prod M χ ψ i-c.t i^m*c.prod M χ ((next M π a)^[m] ψ) i+
          c.t i^m*(c.prod M χ ((next M π a)^[m] ψ) i-
            c.t i*c.prod M χ (next M π a ((next M π a)^[m] ψ)) i) := by
      funext i
      rw [Function.iterate_succ_apply',pow_succ]
      ring
    rw [he']
    exact h₂

/-- Averages with constant coefficients are negligible. -/
theorem Tight.constant (h : c.Tight M a) (e : L) : Negl (c.A M) fun i => c.mean M i fun P =>
    inner M π (emp P)*|∫ u, hide M π u.val e ∂(emp P).toMeasure| := by
  apply Negl.close
  intro ε hε
  refine ⟨fun i => 1/ε*(1/(c.N i:ℝ)),h.size.scale _,Eventually.of_forall fun i => ?_⟩
  have h₁ := c.mean_abs M i (F := fun P => inner M π (emp P)*
      |∫ u, hide M π u.val e ∂(emp P).toMeasure|) (H := fun P => ε*inner₂ M π (emp P)+
      1/(4*ε)*(∫ u, hide M π u.val e ∂(emp P).toMeasure)^2) fun P => by
    let x := inner M π (emp P)
    let y := ∫ u, hide M π u.val e ∂(emp P).toMeasure
    have hx : 0 ≤ x := inner_nonneg M π (emp P)
    have h₂ : ε*x^2+1/(4*ε)*y^2-x*abs y = (2*ε*x-abs y)^2/(4*ε) := by
      rw [← sq_abs y]
      field_simp
      ring
    have h₃ : 0 ≤ (2*ε*x-abs y)^2/(4*ε) := by positivity
    have h₄ := mul_le_mul_of_nonneg_left (inner_sq M π (emp P)) hε.le
    change abs (x*abs y) ≤ _
    rw [abs_of_nonneg (mul_nonneg hx (abs_nonneg y))]
    change ε*x^2 ≤ _ at h₄
    linarith
  rw [c.mean_add,c.mean_mul,c.mean_mul] at h₁
  apply h₁.trans
  apply add_le_add le_rfl
  have hn : 0 < (c.N i:ℝ) := Nat.cast_pos.mpr (c.pos i)
  have h₂ := hide_average (M := M) (π := π) (n := c.N i+1) (c.V i) (c.t i) e
  calc
    _ ≤ 1/(4*ε)*(4/((c.N i+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ 1/(4*ε)*(4/(c.N i:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) hn
      push_cast
      linarith
    _ = 1/ε*(1/(c.N i:ℝ)) := by
      field_simp
    _ ≤ _ := le_abs_self _

end Chain
end Inside
end Visibility

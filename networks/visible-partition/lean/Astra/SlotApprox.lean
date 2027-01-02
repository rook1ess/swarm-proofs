module

public import Astra.RawInput

@[expose] public section
noncomputable section
namespace Astra.Sym
open Supply MeasureTheory

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {M a b u : ℝ} {μ ν D : Law L} {F G : C(Msg L,ℝ) → ℝ}

def SlotApprox (M b u : ℝ) (μ : Law L) (F : C(Msg L,ℝ) → ℝ) :=
  ∀ (f : C(Msg L,ℝ)) {c : ℝ}, 0 ≤ c → (∀ x, |f x| ≤ c) →
    |S.readValue M μ f - F f| ≤ Real.exp (u*(S.upper-1))*S.slotFee M*b*c

theorem slotFee_pos (M : ℝ) : 0 < S.slotFee M := by
  have := one_pos.trans_le S.upper_ge
  unfold slotFee
  positivity

variable {S}
theorem SlotApprox.cons (h : S.SlotApprox M b u μ F) (hu : 0 ≤ u)
    (he : RawExtra M a μ ν D) (ha : a ≤ 1) (hg : ∀ f, G f = F (S.slot a D f)) :
    S.SlotApprox M (b+a^2) (u+a) ν G := by
  intro f c hc hf
  rw [hg]
  apply (abs_sub_le _ (S.readValue M μ (S.slot a D f)) _).trans
  have hi := he.nonneg
  apply (add_le_add (S.raw_replace he hc hf) (h _ (mul_nonneg (Real.exp_pos _).le hc)
    (S.slot_cap hc hf D ⟨hi,ha⟩))).trans
  have hz := (S.slotFee_pos M).le
  have hx := Real.one_le_exp (mul_nonneg (add_nonneg hu hi) (sub_nonneg.mpr S.upper_ge))
  have hh := le_mul_of_one_le_left (show 0 ≤ a^2*S.slotFee M*c by positivity) hx
  rw [add_mul u,Real.exp_add] at hh ⊢
  linarith only [hh]

variable (S) {n : ℕ} [NeZero n] {A : Supply L} {P : RootPlan L}

theorem slot_side (hP : P.Valid S n A) (h : Fits M 0 A) :
    S.SlotApprox M (A.mass*unitRate n) A.mass (raw h (trivialLaw L)) (fun f => P.pay f) := by
  induction hP with
  | start =>
    have he : raw h (trivialLaw L) = trivialLaw L := by
      apply ProbabilityMeasure.toMeasure_injective
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      apply mul_left_cancel₀ h.pos.ne'
      rw [raw_int _ _ g.continuous]
      have hv : (∫ x, g x ∂(trivialLaw L).toMeasure) = g (origin L) := integral_dirac _ _
      simp [moment,blank,hv]
    intro f c _ _
    dsimp only
    rw [he,read_value _ h.pos.le trivial_centered f.continuous,(S.fixed_trivial h.pos.le).2,
      RootPlan.pay_start]
    have hv : (∫ x, f x ∂(trivialLaw L).toMeasure) = f (origin L) := integral_dirac _ _
    simp [hv,blank]
  | @next A P Y _ hp D ih =>
    have ht := h.cap
    rw [push_mass] at ht
    have hh : Fits M 0 A := ⟨h.pos,le_rfl,by linarith [unitRate_pos n]⟩
    have hx : RawExtra M (unitRate n) (raw hh (trivialLaw L)) (raw h (trivialLaw L)) D.law := by
      refine ⟨h.pos,(unitRate_pos n).le,fun f hf => ?_⟩
      rw [mul_sub,raw_int _ _ hf,raw_int _ _ hf,push_int _ _ _ hf,push_mass]
      ring
    rw [push_mass,add_mul,← sq]
    exact (ih hh).cons A.nonneg hx (unitRate_le n) (fun f => P.pay_next S D f n)

end Astra.Sym

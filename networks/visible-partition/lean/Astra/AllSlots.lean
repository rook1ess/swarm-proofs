module

public import Astra.SlotApprox

@[expose] public section
noncomputable section
namespace Astra.Sym
open Supply MeasureTheory FiniteLaw Binary

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {M t a : ℝ} {n m : ℕ} [NeZero n] {A : Supply L} {P : RootPlan L}
    (hP : P.Valid S n A)

include hP in
theorem slot_all (v : Children L m) (ha : a ∈ Set.Icc (0:ℝ) 1) (h : Fits M (m*a) A) :
    S.SlotApprox M (A.mass*unitRate n+m*a^2) (A.mass+m*a)
      (raw h (listLaw v)) (fun f => P.pay (S.hitTest v a f)) := by
  induction m with
  | zero =>
    have hh : Fits M 0 A := by simpa using h
    have he : raw h (listLaw v) = raw hh (trivialLaw L) := by
      apply ProbabilityMeasure.toMeasure_injective
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      apply mul_left_cancel₀ h.pos.ne'
      rw [slots_int _ _ g.continuous,raw_int _ _ g.continuous]
      simp
    rw [he,Nat.cast_zero,zero_mul,add_zero,zero_mul,add_zero]
    simp_rw [show ∀ (f : C(Msg L,ℝ)), S.hitTest v a f = f from fun f => funext fun x => S.hit_start f x v a]
    exact S.slot_side hP hh
  | succ m ih =>
    have ht := h.cap
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have hh : Fits M (m*a) A := ⟨h.pos,mul_nonneg (Nat.cast_nonneg _) ha.1,by linarith [ha.1]⟩
    have hx : RawExtra M a (raw hh (listLaw (Fin.tail v))) (raw h (listLaw v))
        (singleMsg (v 0)) := by
      refine ⟨h.pos,ha.1,fun f hf => ?_⟩
      rw [mul_sub,slots_int _ _ hf,slots_int _ _ hf,singleMsg_int,Fin.sum_univ_succ,Nat.cast_succ]
      simp only [Fin.tail]
      ring
    rw [show A.mass*unitRate n+↑(m+1)*a^2 = A.mass*unitRate n+m*a^2+a^2 by push_cast;ring,
      show A.mass+↑(m+1)*a = A.mass+m*a+a by push_cast;ring]
    apply (ih (Fin.tail v) hh).cons (add_nonneg A.nonneg hh.time) hx ha.2
    intro f
    exact congrArg P.pay (funext fun x => S.hit_next f x v ha)

variable [DecidableEq L]

def slotCharge (M t b : ℝ) :=
  Real.exp ((b+t)*(S.upper-1))*S.slotFee M*(b+t^2)

include hP in
theorem slot_network (p : FiniteLaw (Labels n L)) (h : Fits M t A) (s : Small (t/n) S.upper)
    (f : C(Msg L,ℝ)) (hf : ∀ x, |f x| ≤ 1) :
    |S.readValue M (raw h (empirical p)) f-P.pay (S.hitTest (siteBelief p) (t/n) f)| ≤
      S.slotCharge M t A.mass / n := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ hn
  have hh : Fits M (n*(t/n)) A := by rw [he]; exact h
  have hv := S.slot_all hP (siteBelief p) (Set.Ioo_subset_Icc_self s.domain) hh f zero_le_one hf
  have hd : raw hh (listLaw (siteBelief p)) = raw h (empirical p) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    apply mul_left_cancel₀ h.pos.ne'
    rw [slots_int _ _ g.continuous,raw_int _ _ g.continuous,he,empirical_int,expect_uniform,
      Fintype.card_fin]
    ring
  rw [hd,he] at hv
  apply hv.trans_eq
  unfold slotCharge unitRate
  field_simp

end Astra.Sym

module

public import Astra.FullResidual
public import Astra.Pair

@[expose] public section
noncomputable section
namespace Astra.Comp
open Supply Direction FiniteLaw Signal Binary MeasureTheory
variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L} {n : ℕ} [NeZero n]

inductive Constructed : State S n → Prop
  | empty : Constructed (start S n)
  | step {x : State S n} {Y : Type} [Fintype Y] (h : Constructed x) (D : Direction L Y) :
      Constructed (x.add D)

namespace Constructed
variable {x : State S n} (h : Constructed x)

include h in
theorem budget : MarkBudget S x.signal (n*x.mass) := by
  induction h with
  | empty =>
    change MarkBudget S (Signal.empty _) (n*(0:ℝ))
    rw [mul_zero]
    exact MarkBudget.empty
  | step h D ih =>
    rw [State.add_mass,mul_add,unitRate,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]
    exact ih.both (MarkBudget.mark D)

include h in
theorem partition (hn : 2 ≤ n) :
    ∃ P : RootPlan L, P.Valid S n x.supply ∧
      ∀ i : Fin n, Nonempty (PartitionAt S i x.signal P) := by
  induction h with
  | empty => exact ⟨_,.start,fun i => ⟨PartitionAt.start i⟩⟩
  | step h D ih =>
    obtain ⟨P,hP,hu⟩ := ih
    exact ⟨_,hP.next D,fun i => ⟨(hu i).some.next hn D⟩⟩

include h in
theorem batch (j : ℕ) :
    ∃ y : State S n, Constructed y ∧ y.supply.mass = (x.supply.noise n j).mass ∧
      (∀ f : Msg L → ℝ, Continuous f → y.supply.moment f = (x.supply.noise n j).moment f) ∧
      SamePost y.signal (S.padded x.signal j) (S.model.iid n) := by
  induction j with
  | zero =>
    refine ⟨x,h,by simp [noise_mass],fun f hf => by simp [noise_moment _ _ _ hf],?_⟩
    intro f
    simp only [Sym.padded,after_both,copies_after_zero]
  | succ j ih =>
    obtain ⟨y,hy,hm,he,hp⟩ := ih
    let D := noisyLabel L
    refine ⟨y.add D,hy.step D,?_,?_,?_⟩
    · rw [noise_succ_mass,←hm]; rfl
    · intro f hf
      change (y.supply.addDir n ⟨D.law,D.law_centered⟩).moment f = _
      rw [add_moment _ _ _ hf,he f hf,noise_succ_moment _ _ _ hf]
      simp only [D,noisyLabel_law,Chain.full]
    · intro F
      change (S.model.iid n).after (y.signal.both (noisy S n)).send F = _
      rw [after_both,hp]
      simp only [Sym.padded,after_both,copies_after,
        after_comm _ (noisy S n).send ((noisy S n).copies j).send]

variable {t M : ℝ}

include h in
theorem residual (hn : 2 ≤ n) (s : Small (t/n) S.upper) (j : ℕ)
    (H : Fits M t (x.supply.noise n j)) :
    S.errorMoment (S.data (S.padded x.signal j) s) M (Supply.raw H) ≤
    sampleConstant (Fintype.card L) 2 S.residualRate*
      S.finiteCharge (S.padded x.signal j) s M (x.supply.noise n j).mass := by
  obtain ⟨y,hy,hm,he,hp⟩ := h.batch j
  obtain ⟨P,hP,hu⟩ := hy.partition hn
  have J : Fits M t y.supply := ⟨H.pos,H.time,by rw [hm]; exact H.cap⟩
  have hk : Supply.raw J = Supply.raw H := by
    funext μ
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    apply mul_left_cancel₀ H.pos.ne'
    rw [raw_int _ _ f.continuous,raw_int _ _ f.continuous,he f f.continuous,hm]
  have hb : SamePost (S.data y.signal s) (S.data (S.padded x.signal j) s) (S.model.iid n) := by
    intro f
    rw [Sym.data,Sym.data,after_both,after_both,hp]
  have ht := S.full_residual y.signal s J hP hu
  rw [hk,hm,Sym.errorMoment,hb,Sym.finiteCharge,Sym.cavityCharge,Sym.gainNoise,hb.future,hb] at ht
  exact ht

end Constructed
end Astra.Comp

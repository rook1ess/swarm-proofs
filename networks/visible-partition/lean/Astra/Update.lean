module

public import Astra.PoissonSplit

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter

variable {L : Type*} [Fintype L] (S : Sym L)

/-- Update an arbitrary prior by a single informative message. -/
def revise (x y : Msg L) : Msg L :=
  ⟨fun a => x.val a * S.row a y / S.link x y,
    fun a => div_nonneg (mul_nonneg (x.property.1 _) (S.row_pos _ _).le) (S.link_pos _ _).le,by
    rw [← Finset.sum_div,← S.link_rows,div_self (S.link_pos _ _).ne']⟩

theorem revise_cont : Continuous (Function.uncurry S.revise) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  exact (((coord_cont a).comp continuous_fst).mul ((S.row_cont a).comp continuous_snd)).div
    S.link_cont (fun _ => (S.link_pos _ _).ne')

def advanceTest (f : C(Msg L,ℝ)) (x y : Msg L) := S.link x y * f (S.revise x y)

theorem advanceTest_cont (f : C(Msg L,ℝ)) : Continuous (Function.uncurry (S.advanceTest f)) :=
  S.link_cont.mul (f.continuous.comp S.revise_cont)

theorem advanceTest_right (f : C(Msg L,ℝ)) (x : Msg L) :
    Continuous (S.advanceTest f x) :=
  (S.advanceTest_cont f).comp (continuous_const.prodMk continuous_id)

def transfer (μ : Law L) (f : C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  ⟨fun x => ∫ y, S.advanceTest f x y ∂μ.toMeasure,by
    have hh := continuous_parametric_integral_of_continuous (μ := μ.toMeasure)
      (S.advanceTest_cont f) isCompact_univ
    simp only [Measure.restrict_univ] at hh
    exact hh⟩

variable [Nonempty L] {k : ℕ}

theorem revise_trivial (x : Msg L) : S.revise x (origin L) = x := by
  apply Subtype.ext; funext a
  simp only [revise,link_origin,row_origin,mul_one,div_one]

theorem revise_root (u : Msg L) (v : Children L k) :
    S.revise (S.root v) u = S.root (Fin.cons u v : Children L (k+1)) := by
  apply Subtype.ext; funext a
  change S.branch a v / (qreal L*S.norm v) * S.row a u / S.link (S.root v) u =
    S.branch a (Fin.cons u v : Children L (k+1)) / (qreal L * _)
  rw [norm_cons]
  simp only [branch,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem tested_cons (u : Msg L) (v : Children L k) (f : C(Msg L,ℝ)) :
    S.tested f (Fin.cons u v : Children L (k+1)) = S.norm v * S.advanceTest f (S.root v) u := by
  rw [tested,norm_cons,advanceTest,revise_root,mul_assoc]

def response (μ : Law L) (f : C(Msg L,ℝ)) (k : ℕ) :=
  ∫ z, S.tested f z ∂draws μ k

theorem response_succ (μ : Law L) (f : C(Msg L,ℝ)) (k : ℕ) :
    S.response μ f (k+1) = S.response μ (S.transfer μ f) k := by
  rw [response,draws_cons μ k (S.tested_cont f.continuous)]
  simp only [S.tested_cons,integral_const_mul]
  rfl

theorem response_linear (μ : Law L) (f g : C(Msg L,ℝ)) (a b : ℝ) (k : ℕ) :
    S.response μ (a • f + b • g) k =
      a*S.response μ f k + b*S.response μ g k := by
  have he : S.tested (k := k) (⇑(a • f + b • g)) =
      fun v => a*S.tested f v + b*S.tested g v := by
    ext v; simp only [tested,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]; ring
  rw [response,he,integral_add ((compact_int (S.tested_cont f.continuous)).const_mul _)
    ((compact_int (S.tested_cont g.continuous)).const_mul _),integral_const_mul,integral_const_mul]
  rfl

def payoff (a : ℝ) (μ : Law L) (f : C(Msg L,ℝ)) (k : ℕ) :=
  a*S.site μ k + S.response μ f k

def iterateTest (a : ℝ) (μ : Law L) (f : C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  a • (⟨S.probe μ,S.probe_cont _⟩ : C(Msg L,ℝ)) + (1:ℝ) • S.transfer μ f

theorem payoff_succ (a : ℝ) {μ : Law L} (hm : Centered μ) (f : C(Msg L,ℝ)) (k : ℕ) :
    S.payoff a μ f (k+1) = S.payoff a μ (S.iterateTest a μ f) k := by
  rw [payoff,payoff,response_succ,iterateTest,response_linear,one_mul]
  have he : S.site μ (k+1) - S.site μ k =
      S.response μ ⟨S.probe μ,S.probe_cont _⟩ k := S.site_succ hm k
  linarith [congrArg (fun x => a*x) he]

end Astra.Sym

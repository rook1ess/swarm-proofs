module

public import Astra.SymMoments

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type*} [Fintype L] {μ : Law L} {t : ℝ}

theorem Moment.avg {I : Type*} [Fintype I] (p : FiniteLaw I)
    {F : I → Observable L} {A : I → ℝ} (h : ∀ i, Moment μ t (F i) (A i)) :
    Moment μ t (fun k v => p.expect (fun i => F i k v)) (p.expect A) :=
  Moment.total (fun i => (h i).scale (p.weight i))

theorem bias_mean [Nonempty L] (hm : Centered μ) (a : L) :
    ∫ u, bias a u ∂μ.toMeasure = 0 := by
  have hc : Integrable (fun u : Msg L => qreal L*u.val a) μ.toMeasure :=
    (compact_int (coord_cont _)).const_mul _
  unfold bias
  rw [integral_sub hc (integrable_const _),integral_const_mul,hm a,mul_inv_cancel₀ (qpos L).ne']
  simp

namespace Sym
variable (S : Sym L)

def two (μ : Law L) (t : ℝ) (a b : L) := t*S.r^2 * second μ a b

def three (μ : Law L) (t : ℝ) (a b c : L) :=
  S.two μ t a b + S.two μ t a c + S.two μ t b c + t*S.r^3*third μ a b c

variable [Nonempty L]

theorem row_triple (hm : Centered μ) (a b c : L) (t : ℝ) :
    t*((∫ u, S.row a u*S.row b u*S.row c u ∂μ.toMeasure)-1) = S.three μ t a b c := by
  let f := fun u : Msg L => bias a u*bias b u*bias c u
  let g := fun i j (u : Msg L) => S.row i u*S.row j u
  have hi : Integrable f μ.toMeasure :=
    compact_int (((bias_cont a).mul (bias_cont b)).mul (bias_cont c))
  have hj (i j) : Integrable (g i j) μ.toMeasure :=
    compact_int ((S.row_cont _).mul (S.row_cont _))
  have hk (i) : Integrable (S.row i) μ.toMeasure := compact_int (S.row_cont _)
  have he (u : Msg L) :
      S.row a u*S.row b u*S.row c u = S.r^3*f u + g a b u + g a c u + g b c u -
        S.row a u - S.row b u - S.row c u + 1 := by
    unfold f g row bias; ring
  have h0 := hi.const_mul (S.r^3)
  have h1 := h0.add (hj a b)
  have h2 := h1.add (hj a c)
  have h3 := h2.add (hj b c)
  have h4 := h3.sub (hk a)
  have h5 := h4.sub (hk b)
  have h6 := h5.sub (hk c)
  simp only [he]
  have heq := integral_add h6 (integrable_const (1 : ℝ))
  rw [integral_sub' h5 (hk c),integral_sub' h4 (hk b),integral_sub' h3 (hk a),
    integral_add' h2 (hj b c),integral_add' h1 (hj a c),integral_add' h0 (hj a b)] at heq
  simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul, S.row_mean hm] at heq
  rw [heq]
  have hrow (i j) : ∫ u, g i j u ∂μ.toMeasure = S.r^2*second μ i j+1 :=
    sub_eq_iff_eq_add.mp (S.row_cross hm i j)
  simp only [hrow,show (∫ u, f u ∂μ.toMeasure) = third μ a b c from rfl,three,two]
  simp; ring

theorem triple_moment (hm : Centered μ) (t : ℝ) (a b c : L) :
    Moment μ t (fun _ z => S.branch a z*S.branch b z*S.branch c z)
      (Real.exp (S.three μ t a b c)) := by
  have hc : Continuous (fun u => S.row a u*S.row b u*S.row c u) :=
    ((S.row_cont _).mul (S.row_cont _)).mul (S.row_cont _)
  have h := Moment.product μ t hc
  apply h.congr
  · intro k v
    simp only [branch, Finset.prod_mul_distrib]
  · rw [S.row_triple hm]

open FiniteLaw

def avg2 (μ : Law L) (t : ℝ) :=
  (uniform L).expect (fun a => Real.exp (S.two μ t a a))

def mix2 (μ : Law L) (t : ℝ) :=
  (uniform L).expect (fun a => (uniform L).expect (fun b => Real.exp (S.two μ t a b)))

def avg3 (μ : Law L) (t : ℝ) :=
  (uniform L).expect (fun a => (uniform L).expect (fun b => Real.exp (S.three μ t a a b)))

def mix3 (μ : Law L) (t : ℝ) :=
  (uniform L).expect fun a => (uniform L).expect fun b =>
    (uniform L).expect fun c => Real.exp (S.three μ t a b c)

def meanSquare {k : ℕ} (v : Children L k) :=
  (uniform L).expect fun a => S.branch a v*S.branch a v

theorem mean_eq {k : ℕ} (v : Children L k) :
    (uniform L).expect (fun a => S.branch a v) = S.norm v :=
  expect_uniform _

theorem avg2_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ => S.meanSquare) (S.avg2 μ t) :=
  Moment.avg (uniform L) fun a => S.branch_cross hm t a a

theorem mix2_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => S.norm z*S.norm z) (S.mix2 μ t) := by
  have h := Moment.avg (uniform L) fun a => Moment.avg (uniform L) fun b =>
    S.branch_cross hm t a b
  apply h.congr _ rfl
  intro k v
  simp only [expect_mul_left,expect_mul_right,mean_eq]

theorem avg3_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => S.meanSquare z*S.norm z) (S.avg3 μ t) := by
  have h := Moment.avg (uniform L) fun a => Moment.avg (uniform L) fun b =>
    S.triple_moment hm t a a b
  apply h.congr _ rfl
  intro k v
  simp only [expect_mul_left,expect_mul_right,mean_eq,meanSquare]

theorem mix3_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => S.norm z*S.norm z*S.norm z) (S.mix3 μ t) := by
  have h := Moment.avg (uniform L) fun a => Moment.avg (uniform L) fun b =>
    Moment.avg (uniform L) fun c => S.triple_moment hm t a b c
  apply h.congr _ rfl
  intro k v
  simp only [expect_mul_left,expect_mul_right,mean_eq]

end Sym
end Astra

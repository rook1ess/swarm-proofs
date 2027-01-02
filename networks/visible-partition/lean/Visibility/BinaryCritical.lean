module
public import Visibility.EnvelopeDerivative
public import Visibility.Signs
public import Visibility.DegreeTheorem

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Real
namespace Critical

/-- Density 4 multiplies the mean-one kernel with rows (3/2,1/2). -/
def model : SBM Bool where
  prior := fair
  full i := by cases i <;> norm_num [fair,coin,clip]
  kernel a b := 1 + sign a * sign b / 2
  symmetric a b := by rw [mul_comm]
  positive a b := by cases a <;> cases b <;> norm_num [sign]

theorem actual (a b : Bool) :
    4 * model.kernel a b = (if a = b then 6 else 2) := by
  cases a <;> cases b <;> norm_num [model,sign]

theorem half (a : Bool) : model.prior.weight a = 1/2 := by
  cases a <;> norm_num [model,fair,coin,clip]

theorem degree_one (a : Bool) : model.degree a = 1 := by
  rw [SBM.degree,expect,Fintype.sum_bool,half,half]
  cases a <;> norm_num [model,sign]

theorem fields (v : Msg Bool) :
    model.field true v = (3*v.val true + v.val false)/2 ∧
    model.field false v = (v.val true + 3*v.val false)/2 := by
  simp only [SBM.field,linearTest,Fintype.sum_bool,model,sign,Bool.false_eq_true,↓reduceIte]
  constructor <;> ring

def symKL (x y : ℝ) := (x-y) * (log x - log y)

theorem odds_strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : y < x) :
    2 * (log (3*x+y) - log (x+3*y)) < log x - log y := by
  have h : ((3*x+y)/(x+3*y))^2 < x/y := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) hy]
    linarith [pow_pos (sub_pos.mpr he) 3]
  have hl := log_lt_log (by positivity) h
  rw [log_pow,log_div (by positivity) (by positivity),log_div hx.ne' hy.ne'] at hl
  norm_num at hl
  exact hl

theorem contraction {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/2 * (log (3*x+y) - log (x+3*y)) ≤ symKL x y / 4 ∧
    ((x-y)/2 * (log (3*x+y) - log (x+3*y)) = symKL x y / 4 → x=y) := by
  rcases lt_trichotomy x y with h|h|h
  · have hu := mul_lt_mul_of_pos_left (odds_strict hy hx h) (sub_pos.mpr h)
    rw [add_comm (3*y) x,add_comm y (3*x)] at hu
    unfold symKL
    constructor
    · linarith
    · intro; exfalso; linarith
  · subst y; simp [symKL]
  · have hu := mul_lt_mul_of_pos_left (odds_strict hx hy h) (sub_pos.mpr h)
    unfold symKL
    constructor
    · linarith
    · intro; exfalso; linarith

def score (v : Msg Bool) := symKL (model.field true v) (model.field false v) / 2

theorem score_cont : Continuous score := by
  have hp := model.field_cont true
  have hn := model.field_cont false
  exact ((hp.sub hn).mul ((hp.log fun v => (model.field_pos _ v).ne').sub
    (hn.log fun v => (model.field_pos _ v).ne'))).div_const _

variable {k : ℕ}

def info (v : Children Bool k) := symKL (model.star 4 true v) (model.star 4 false v)

theorem info_cont : Continuous (info (k := k)) := by
  have hp := model.star_cont (k := k) 4 true
  have hn := model.star_cont (k := k) 4 false
  exact (hp.sub hn).mul ((hp.log fun v => (model.star_pos _ _ v).ne').sub
    (hn.log fun v => (model.star_pos _ _ v).ne'))

theorem score_identity (v : Children Bool k) :
    let x := model.star 4 true v
    let y := model.star 4 false v
    model.test 4 score v = (x-y)/2 * (log (3*x+y) - log (x+3*y)) := by
  let x := model.star 4 true v
  let y := model.star 4 false v
  let m := model.mass 4 v
  have hx : 0 < x := model.star_pos _ _ _
  have hy : 0 < y := model.star_pos _ _ _
  have hm : 0 < m := model.mass_pos _ _
  have hp : model.field true (model.root 4 v) = (3*x+y)/(2*m) := by
    rw [(fields _).1]
    change (3*(x/m) + y/m)/2 = _
    field_simp
  have hn : model.field false (model.root 4 v) = (x+3*y)/(2*m) := by
    rw [(fields _).2]
    change (x/m + 3*(y/m))/2 = _
    field_simp
  dsimp only
  rw [SBM.test,score,symKL,hp,hn,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  change m * _ = (x-y)/2 * (log (3*x+y) - log (x+3*y))
  field_simp
  ring

theorem info_gap (v : Children Bool k) :
    model.test 4 score v ≤ info v / 4 ∧
    (model.test 4 score v = info v / 4 → model.star 4 true v = model.star 4 false v) := by
  rw [score_identity]
  exact contraction (model.star_pos _ _ _) (model.star_pos _ _ _)

end Critical
end Visibility

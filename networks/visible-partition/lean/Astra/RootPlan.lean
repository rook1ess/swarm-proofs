module

public import Astra.MarkReplacement
public import Astra.Price

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal Supply

structure RootPlan (L : Type) where
  I : Type
  Y : Type
  [fi : Fintype I]
  [fy : Fintype Y]
  flags : @FiniteLaw I fi
  count : I → ℕ
  read : I → @Signal L Y fy

attribute [instance] RootPlan.fi RootPlan.fy

variable {L Z : Type} [Fintype L] [Nontrivial L] [Fintype Z] (S : Sym L)
    (n : ℕ) [NeZero n] (D : Direction L Z)

def Direction.rootMark (b : Bool) : Signal L Z :=
  if b then D.vertexRead S else Signal.neutral D.base L

namespace RootPlan
def start (L : Type) : RootPlan L :=
  ⟨Unit,Unit,uniform Unit,fun _ => 0,fun _ => Signal.empty L⟩

def next (P : RootPlan L) : RootPlan L :=
  ⟨P.I × Bool,P.Y × Z,P.flags.bind (fun _ => coin (unitRate n)),
    fun v => P.count v.1 + (if v.2 then 1 else 0),
    fun v => (P.read v.1).both (D.rootMark S v.2)⟩

inductive Valid : Supply L → RootPlan L → Prop
  | start : Valid blank (RootPlan.start L)
  | next {A : Supply L} {P : RootPlan L} {Y : Type} [Fintype Y] (h : Valid A P)
      (D : Direction L Y) :
      Valid (A.push (unitRate_pos n).le ⟨D.law,D.law_centered⟩) (P.next S n D)

variable {n S} {P : RootPlan L} {A : Supply L}

theorem Valid.bounds (h : Valid S n A P) :
    ∀ i a y, (P.read i).lr a y ∈ Set.Icc (S.lower^P.count i) (S.upper^P.count i) := by
  induction h with
  | start => simp [RootPlan.start,Signal.empty]
  | @next A P Y _ h D ih =>
    rintro ⟨i,b⟩ a ⟨y,z⟩
    change (P.read i).lr a y*(D.rootMark S b).lr a z ∈
      Set.Icc (S.lower^(P.count i+(if b then 1 else 0))) (S.upper^(P.count i+(if b then 1 else 0)))
    cases b
    · simpa [Direction.rootMark,Signal.neutral] using! ih i a y
    · simp only [Direction.rootMark,↓reduceIte,pow_succ]
      have hv := S.row_lower a (D.msg z)
      exact ⟨mul_le_mul (ih i a y).1 hv S.lower_pos.le ((P.read i).pos a y).le,
        mul_le_mul (ih i a y).2 (S.row_upper a (D.msg z)) (S.row_pos _ _).le
          (pow_nonneg (one_pos.trans_le S.upper_ge).le _)⟩

theorem Valid.exponential (h : Valid S n A P) {c : ℝ} (hc : 1 ≤ c) :
    P.flags.expect (fun i => c^(P.count i)) ≤ Real.exp (A.mass*(c-1)) := by
  induction h with
  | start => simp [RootPlan.start,blank]; exact (expect_const _ _).le
  | @next A P Y _ h D ih =>
    change (P.flags.bind (fun _ => coin (unitRate n))).expect
      (fun z => c^(P.count z.1+(if z.2 then 1 else 0))) ≤ _
    rw [expect_bind,push_mass,add_mul,Real.exp_add]
    have he (i : P.I) : (coin (unitRate n)).expect (fun b => c^(P.count i+(if b then 1 else 0))) =
        c^(P.count i)*(unitRate n*(c-1)+1) := by
      rw [coin_mean ⟨(unitRate_pos _).le,unitRate_le _⟩]
      simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_succ]
      ring
    simp only [he,expect_mul_right]
    exact mul_le_mul ih (Real.add_one_le_exp _)
      (add_nonneg (mul_nonneg (unitRate_pos _).le (sub_nonneg.mpr hc)) zero_le_one)
      (Real.exp_pos _).le

end RootPlan
end Astra

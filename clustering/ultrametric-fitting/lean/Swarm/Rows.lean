module
public import Swarm.Solver
public import Swarm.Execute

@[expose] public section
namespace Fit.FM
open Finset
variable {α β : Type}
def num (v : ℚ) : Row α := ⟨v, fun _ => 0⟩
def coord [DecidableEq α] (j : α) : Row α := ⟨0, fun i => if i = j then 1 else 0⟩
def plus (r u : Row α) : Row α := ⟨r.b + u.b, fun i => r.c i + u.c i⟩
def minus (r u : Row α) : Row α := ⟨r.b - u.b, fun i => r.c i - u.c i⟩
def scale (v : ℚ) (r : Row α) : Row α := ⟨v * r.b,fun i => v * r.c i⟩
def total (B : Finset β) (f : β → Row α) : Row α :=
  ⟨∑ j ∈ B, (f j).b,fun i => ∑ j ∈ B, (f j).c i⟩

def eqRows (r u : Row α) := [minus r u, minus u r]
def Holds (S : Finset α) (x : α → ℝ) (R : List (Row α)) :=
  ∀ r ∈ R, 0 ≤ valR S x r

variable (S : Finset α) (x : α → ℝ)
@[simp] theorem val_num (v : ℚ) : valR S x (num v) = v := by simp [valR,num]
theorem val_coord [DecidableEq α] {j} (h : j ∈ S) : valR S x (coord j) = x j := by
  simp [valR,coord,apply_ite Rat.cast,ite_mul,h]

@[simp] theorem val_plus (r u : Row α) : valR S x (plus r u) = valR S x r + valR S x u := by
  simp only [valR,plus,Rat.cast_add,add_mul,sum_add_distrib]; ring
@[simp] theorem val_minus (r u : Row α) : valR S x (minus r u) = valR S x r - valR S x u := by
  simp only [valR,minus,Rat.cast_sub,sub_mul,sum_sub_distrib]; ring
@[simp] theorem val_scale (v : ℚ) (r : Row α) : valR S x (scale v r) = (v:ℝ) * valR S x r := by
  simp only [valR,scale,Rat.cast_mul,mul_assoc,← mul_sum]; ring
@[simp] theorem val_total (B : Finset β) (f : β → Row α) :
    valR S x (total B f) = ∑ j ∈ B, valR S x (f j) := by
  simp only [valR,total,Rat.cast_sum,sum_mul,sum_add_distrib]
  rw [sum_comm (s := S)]

@[simp] theorem holds_eq (r u : Row α) : Holds S x (eqRows r u) ↔ valR S x r = valR S x u := by
  simp [Holds,eqRows,le_antisymm_iff, and_comm]

@[simp] theorem holds_append (R T : List (Row α)) :
    Holds S x (R ++ T) ↔ Holds S x R ∧ Holds S x T := by
  simp [Holds,or_imp,forall_and]

@[simp] theorem holds_one (r : Row α) : Holds S x [r] ↔ 0 ≤ valR S x r := by simp [Holds]

@[simp] theorem holds_all (B : List β) (f : β → List (Row α)) :
    Holds S x (B.flatMap f) ↔ ∀ j ∈ B, Holds S x (f j) := by
  simp only [Holds,List.mem_flatMap]; aesop
end Fit.FM

namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev Var (ι : Type) := Option ((ι × ι) × ℚ)
abbrev Lin (ι : Type) := Row (Var ι)

def points (ι : Type) [Fintype ι] [LinearOrder ι] : List ι := univ.sort
def pairs (ι : Type) [Fintype ι] [LinearOrder ι] := (points ι).product (points ι)

@[simp] theorem mem_points (i : ι) : i ∈ points ι := by simp [points]
@[simp] theorem mem_pairs (e : ι × ι) : e ∈ pairs ι := by cases e; simp [pairs]

def keys (ι : Type) [Fintype ι] [LinearOrder ι] (L : Finset ℚ) : List (Var ι) :=
  (((pairs ι).product L.sort).map some).dedup

def vars (ι : Type) [Fintype ι] [LinearOrder ι] (L : Finset ℚ) :=
  support none (keys ι L)

@[simp] theorem keys_no (L : Finset ℚ) : (none : Var ι) ∉ keys ι L := by simp [keys]
@[simp] theorem mem_vars (L : Finset ℚ) (e : ι × ι) (h : ℚ) :
    some (e,h) ∈ vars ι L ↔ h ∈ L := by simp [vars,support,keys]
@[simp] theorem goal_var (L : Finset ℚ) : (none : Var ι) ∈ vars ι L := by simp [vars,support]

def massRow (e : ι × ι) (h : ℚ) : Lin ι := coord (some (e,h))
def normRow (L : Finset ℚ) (e : ι × ι) := total L (massRow e)
def sepRow (L : Finset ℚ) (s : ℚ) (e : ι × ι) :=
  total L fun h => if s < h then massRow e h else num 0
def objRow (D : Data ι) (L : Finset ℚ) :=
  total univ fun e => total L fun h => scale ((h - D e)^2) (massRow e h)

def edgeRows (L : Finset ℚ) (e : ι × ι) : List (Lin ι) :=
  eqRows (normRow L e) (num 1) ++
    L.sort.flatMap fun h => eqRows (massRow e h) (massRow e.swap h)

def layerRows (ι : Type) [Fintype ι] [LinearOrder ι] (L : Finset ℚ) (s : ℚ) : List (Lin ι) :=
  ((points ι).flatMap fun i => eqRows (sepRow L s (i,i)) (num 0)) ++
  ((pairs ι).flatMap fun e => (points ι).flatMap fun k =>
    [minus (plus (sepRow L s (e.1,k)) (sepRow L s (k,e.2))) (sepRow L s e)])

/-- Nonnegativity is implicit. The variable none majorizes the cost.
The other variables correspond to ordered pairs and grid heights. -/
def rows (D : Data ι) (L : Finset ℚ) : List (Lin ι) :=
  ((pairs ι).flatMap (edgeRows L)) ++ (L.sort.flatMap (layerRows ι L)) ++
    [minus (coord none) (objRow D L)]

end Fit.Rational
end

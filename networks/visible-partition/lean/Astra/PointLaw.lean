module

public import Astra.WidthExclusion
public import Astra.Supports

@[expose] public section
noncomputable section
namespace Astra
open Grid Supply Binary FiniteLaw Direction Signal

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L]
  {S : Sym L} {n : ℕ} [NeZero n] {t M : ℝ}

namespace Sym
variable (S)

theorem noise_exact {Y : Type} [Fintype Y] (B : Signal (Labels n L) Y)
    (s : Small (t/n) S.upper) (j : ℕ) :
    S.noiseSlope B s j = S.coupling (S.windowLaw B s j) (reveal L) := by
  have hx : SamePost (S.data (S.padded B j) s) (S.graphBatch B s j) (S.model.iid n) :=
    fun f => after_swap _ _ _ _ f
  rw [windowLaw,← noisyLabel_law,← Direction.after_mark,hx]
  rfl

theorem probe_order {μ ν ρ : Law L} (h : Refines μ ν) (hp : Centered ρ) :
    S.coupling ν ρ-S.coupling μ ρ ≤
      S.coupling ν (reveal L)-S.coupling μ (reveal L) := by
  have he := S.polarize h (refines_reveal hp)
  rw [S.coupling_comm ρ ν,S.coupling_comm ρ μ,S.coupling_comm (reveal L) ν,
    S.coupling_comm (reveal L) μ] at he
  exact he

theorem H_order {μ ν : Law L} (hm : Centered μ) (hn : Centered ν) (h : Refines μ ν) :
    S.Hamiltonian ν-S.Hamiltonian μ ≤
      S.coupling ν (reveal L)-S.coupling μ (reveal L) := by
  unfold Hamiltonian
  linarith only [S.probe_order h hm,S.probe_order h hn,S.coupling_comm ν μ]

theorem exact_star {A : Supply L} (h : Fits M t A) :
    S.TestedBound (S.readError M (Supply.raw h) (S.star t A).val) 0 S.testBase := by
  rw [S.star_eq h]
  intro x k f hf
  rw [weighted,readError,Supply.raw_eq h (S.choice h),
    S.read_value h.pos.le (input h (S.choice h)).property (S.weight_cont x hf.cont)]
  change |evalLaw (S.choice h).val _ - evalLaw ((S.field h).T (S.choice h)).val _| ≤ _
  rw [S.choice_fixed,sub_self,abs_zero,zero_mul]

end Sym

namespace Comp.Side
variable (a : Side) (x : State S n) (s : Small (t/n) S.upper)

def point (a : Side) (x : State S n) (s : Small (t/n) S.upper) (i : ℕ) : Law L :=
  match a with
  | graph => S.windowLaw x.signal s i
  | field => (S.selected n x.supply t i).val

def expense (a : Side) (x : State S n) (s : Small (t/n) S.upper) (i : ℕ) :=
  match a with
  | graph => S.graphRisk x s i
  | field => (0:ℝ)

def line (a : Side) (x : State S n) (t : ℝ) (i : ℕ) := n*a.raw x t i
def gradient (a : Side) (x : State S n) (s : Small (t/n) S.upper) (i : ℕ) :=
  S.coupling (a.point x s i) (reveal L)

theorem point_mean (i : ℕ) : Centered (a.point x s i) := by
  cases a
  · exact S.avg_centered _
  · exact (S.selected n x.supply t i).property

theorem expense_bounds (i : ℕ) : a.expense x s i ∈ Set.Icc (0:ℝ) S.riskCap := by
  cases a
  · exact S.graphRisk_range x s i
  exact ⟨le_rfl,S.riskCap_pos.le⟩

theorem point_order (ht : 0 ≤ t) {i j : ℕ} (h : i ≤ j) :
    Refines (a.point x s i) (a.point x s j) := by
  cases a
  · exact S.window_order x.signal s h
  · exact S.noise_mono ht x.supply h

theorem curve (ht : 0 ≤ t) : Curve (a.gradient x s) S.markBound :=
  ⟨fun _ _ hij => S.coupling_inc (a.point_order x s ht hij) reveal_centered,
    fun _ => ⟨S.coupling_nonneg _ _,S.coupling_cap _ _⟩⟩

theorem shape (ht : 0 ≤ t) : Shape (a.line x t) (a.gradient x s) S.markBound := by
  have hh (i : ℕ) : a.gradient x s i ≤ diffSeq (a.line x t) i ∧
      diffSeq (a.line x t) i ≤ a.gradient x s (i+1) := by
    cases a with
    | graph =>
      have he : diffSeq (graph.line x t) i = graph.gradient x s i :=
        ((S.steps x.signal s).2 i).trans (S.noise_exact x.signal s i)
      exact ⟨he.ge,he.le.trans ((graph.curve x s ht).mono (Nat.le_succ _))⟩
    | field =>
      have he := S.analytic_inc n x.supply ht i (Chain.full L)
      rw [S.analytic_next,mul_sub] at he
      exact he
  exact ⟨a.curve x s ht,fun i => (hh i).1,fun i => (hh i).2⟩

theorem point_mark (ht : 0 ≤ t) (i : ℕ) {Y : Type} [Fintype Y] (D : Direction L Y) :
    S.coupling (a.point x s i) D.law ≤ a.line (x.add D) t i-a.line x t i ∧
    a.line (x.add D) t i-a.line x t i ≤ S.coupling (a.point x s (i+1)) D.law := by
  rw [line,line,← mul_sub]
  cases a with
  | graph =>
    have he := S.graph_dir x.signal s D i
    exact ⟨he.ge,he.le.trans (S.coupling_inc (S.window_order x.signal s (Nat.le_succ i))
      D.law_centered)⟩
  | field => exact S.analytic_inc n x.supply ht i ⟨D.law,D.law_centered⟩

end Comp.Side
end Astra

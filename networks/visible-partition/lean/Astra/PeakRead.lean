module

public import Astra.PeakBudget

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def ReadBound (S : Sym L) (T C A : ℝ) :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] {R K t : ℝ} {x : State S n} {a : Side} {j : ℕ}
    (h : Peak a x m T R K j t),
    S.TestedBound (S.readError (room T) (Supply.raw (h.region (2*j) (by omega))) h.ν)
      (C*Real.sqrt h.avgErr+S.noiseLip (room T)*(j/R^2)+A*Real.sqrt h.J) S.testBase

omit [DecidableEq L] in
theorem noiseLip_pos (S : Sym L) (hM : 0 ≤ M) : 0 ≤ S.noiseLip M := by
  have := S.readFactor_nonneg hM
  have := one_pos.trans_le S.upper_ge
  unfold Sym.noiseLip; positivity

theorem read_bound (hT : 0 ≤ T) (hc : S.MarkedEstimate (room T) C) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ReadBound S T C A := by
  have hm : 0 ≤ room T := by unfold room; positivity
  obtain ⟨A,hA,ha⟩ := S.chain_average hm
  refine ⟨A,hA,?_⟩
  intro n m _ _ R K t x a j h
  let i (z : Node m) := index m j z.val
  let f (z : Node m) := a.flip.expense x h.small (i z)
  let e (z : Node m) := C*Real.sqrt (f z) + S.noiseLip (room T)*(j/R^2)
  have h₀ := h.region (2*j) (by omega)
  have he (z : Node m) :
      S.TestedBound (S.readError (room T) (Supply.raw h₀) (a.flip.cloud x h.small m j z))
        (e z) S.testBase := by
    have hi : i z ∈ Set.Icc j (3*j) := index_bounds m j z.property
    have hh := h.region (i z) (hi.2.trans (Nat.le_succ _))
    have hx := a.flip.point_residual x h.small h.built h.scale.large hc (i z) hh
    have hd : |(i z:ℝ)*unitRate n-((2*j:ℕ):ℝ)*unitRate n| ≤ j/R^2 := by
      rw [h.scale.square,div_eq_mul_one_div,← sub_mul,abs_mul,abs_of_pos (unitRate_pos n)]
      apply mul_le_mul_of_nonneg_right _ (unitRate_pos n).le
      rw [abs_le]
      have hl : (j:ℝ) ≤ i z := Nat.cast_le.mpr hi.1
      have hu : (i z:ℝ) ≤ 3*j := by exact_mod_cast hi.2
      push_cast
      constructor <;> linarith
    exact Sym.TestedBound.weaken S (S.read_shift hh h₀ _ hx)
      (add_le_add_right (mul_le_mul_of_nonneg_left hd (noiseLip_pos S hm)) _)
      (zero_le_one.trans S.base_gt.le) le_rfl
  have hf := ha _ (raw_common h₀) (law m) _ (a.flip.cloud_order x h.small m j h.time.1.le) e he
  refine Sym.TestedBound.weaken S hf ?_ (zero_le_one.trans S.base_gt.le) le_rfl
  have hh : (law m).expect f ≤ h.avgErr := by
    exact expect_mono _ fun z => le_add_of_nonneg_right
      (a.flip.expense_bounds x h.small (i z+1)).1
  have hs := (law m).expect_sqrt_le f (fun z => (a.flip.expense_bounds x h.small (i z)).1)
  unfold e
  rw [expect_add,expect_mul_left,expect_const]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (hs.trans (Real.sqrt_le_sqrt hh)) hC) _) _

end Astra.Comp.Side

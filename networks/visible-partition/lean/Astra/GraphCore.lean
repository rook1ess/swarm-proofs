module

public import Astra.TiltControl

@[expose] public section
noncomputable section
namespace Astra.Sym
open Astra.Comp Binary Supply Signal
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] {t M : ℝ} (x : State S n) (s : Small (t/n) S.upper)

def risk (j : ℕ) (V : ℝ) :=
  unitRate n + Real.sqrt (S.noiseSlope x.signal s (j+1)-S.noiseSlope x.signal s j) + V

def MarkedEstimate (M C : ℝ) :=
  ∀ {n : ℕ} [NeZero n] (x : State S n), Constructed x → 2 ≤ n →
    ∀ {t : ℝ} (s : Small (t/n) S.upper) (j : ℕ) (H : Fits M t (x.supply.noise n j))
      (V : ℝ), 0 ≤ V → (∀ D : Direction L Bool, S.predictionVariance x.signal s D j ≤ V) →
      |S.enrichSlope (S.padded x.signal j) t-S.Hamiltonian (S.windowLaw x.signal s j)| ≤
        C*S.risk x s j V ∧
      S.TestedBound (S.readError M (Supply.raw H) (S.windowLaw x.signal s j))
        (C*Real.sqrt (S.risk x s j V)) S.testBase

theorem graph_core (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ S.MarkedEstimate M C := by
  obtain ⟨B,hB,hb⟩ := S.residual_cap (M := M)
  obtain ⟨F,A,hA,ha⟩ := S.tilt_graph hM
  obtain ⟨G,D,hD,hd⟩ := S.sharp_slope hM
  let E := M*fee S.lower S.upper+2*S.upper^2
  let H := Real.sqrt S.corrCost
  have hf := fee_pos S.lower_pos (one_pos.trans_le S.upper_ge)
  have he : 0 ≤ E := by unfold E; positivity
  have hh : 0 ≤ H := Real.sqrt_nonneg _
  refine ⟨E+H+D*(B+1)+A*Real.sqrt (B+1),by positivity,?_⟩
  intro n _ y hy hn u sh j fit V hv hV
  let g := S.noiseSlope y.signal sh
  let z := Real.sqrt (g (j+1)-g j)
  let J := S.data (S.padded y.signal j) sh
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hr := (unitRate_pos n).le
  have hm : u ≤ M := by linarith [fit.cap,(y.supply.noise n j).nonneg]
  have hw : 0 ≤ S.risk y sh j V := add_nonneg (add_nonneg hr hz) hv
  have hq : 1/n + S.errorMoment J M (Supply.raw fit) + V ≤
      (B+1)*S.risk y sh j V := by
    change unitRate n + _ + V ≤ (B+1)*(unitRate n + z + V)
    have hl : S.errorMoment J M (Supply.raw fit) ≤ B*(unitRate n + z) := hb y hy hn sh j fit
    nlinarith only [hl,hz,mul_nonneg hB.le hv]
  constructor
  · apply (hd M ⟨hM,le_rfl⟩ _ (raw_common fit) y.signal sh j V hv (fun R _ => hV R)).trans
    have hu : (u*fee S.lower S.upper+2*S.upper^2)/n ≤ E*S.risk y sh j V := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hm hf.le) le_rfl)
        (le_trans (le_add_of_nonneg_right hz) (le_add_of_nonneg_right hv)) hr he
    rw [Real.sqrt_mul S.corrCost_pos.le]
    have hi : H*z ≤ H*S.risk y sh j V :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hr).trans (le_add_of_nonneg_right hv)) hh
    apply (add_le_add (add_le_add hu hi) (mul_le_mul_of_nonneg_left hq hD.le)).trans
    linarith only [mul_nonneg (show 0 ≤ A*Real.sqrt (B+1) by positivity) hw]
  · have hx : SamePost J (S.graphBatch y.signal sh j) (S.model.iid n) :=
      fun f => after_swap _ _ _ _ f
    have hi := ha _ (raw_common fit) J V hv (fun R _ => by rw [hx.increment]; exact hV R)
    apply TestedBound.weaken S hi _ (one_pos.trans S.base_gt).le le_rfl
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) hA.le).trans
    rw [Real.sqrt_mul (by positivity : 0 ≤ B+1),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)

end Astra.Sym

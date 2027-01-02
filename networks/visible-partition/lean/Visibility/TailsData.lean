module
public import Visibility.TailsWindow
public import Visibility.GatedChannel
public import Visibility.BalancedNoisy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The logarithm of the likelihood of a graph with marks is concentrated. Layers
of thin marks can be split off the channel. -/

set_option linter.unusedSectionVars false

namespace Tails
open Pin Real Side MarkFlow
variable {X Y Z Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω]
  {P : FiniteLaw X} {N N' δ δ' B : ℝ}

theorem Light.mono {A : Side X Ω} (h : Light P A N δ) (hN : N ≤ N') (hδ : δ' ≤ δ) :
    Light P A N' δ' := fun u hu => (h u (hu.trans hδ)).trans
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN (sq_nonneg u)))

theorem gate_direct (W : Side X Y) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ x y, |W.direct x y| ≤ B) (x : X) (s : Y ⊕ Unit) : |(gate W hp).direct x s| ≤ B := by
  cases s with
  | inl y =>
    have he : (gate W hp).direct x (.inl y) = W.direct x y :=
      congrArg log (mul_div_mul_left _ _ hp.1.ne')
    rw [he]
    exact h x y
  | inr u =>
    have he : (gate W hp).direct x (.inr u) = 0 :=
      (congrArg log (div_self (sub_pos.mpr hp.2).ne')).trans log_one
    rwa [he,abs_zero]

theorem append_direct (W : Side X Y) (V : Side X Z) {B D : ℝ}
    (h : ∀ x y, |W.direct x y| ≤ B) (h' : ∀ x y, |V.direct x y| ≤ D) (x : X) (z : Y × Z) :
    |(W.append V).direct x z| ≤ B+D := by
  rw [show z = (z.1,z.2) from rfl,direct_append]
  exact (abs_add_le _ _).trans (add_le_add (h _ _) (h' _ _))

theorem info_le (W : Side X Y) (Q : FiniteLaw X) (h : ∀ x y, |W.direct x y| ≤ B) :
    W.info Q ≤ B := by
  rw [← score_mean]
  exact (expect_mono _ fun y => (le_abs_self _).trans (W.score_le Q h y)).trans_eq
    (expect_const _ _)

variable {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L]

theorem noisy_direct (a b : L) : |(noisy : Side L L).direct a b| ≤ 1 := by
  have hc : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hr : ((noisy : Side L L).kernel a).weight b/(noisy : Side L L).base.weight b ∈
      Set.Icc (1/2:ℝ) 2 := by
    change MarkFlow.scale L*(1+if a=b then 1 else 0)/(Fintype.card L:ℝ)⁻¹ ∈ _
    unfold MarkFlow.scale
    have h : ((Fintype.card L:ℝ)+1)⁻¹*(1+if a=b then 1 else 0)/(Fintype.card L:ℝ)⁻¹ =
        (Fintype.card L:ℝ)*(1+if a=b then 1 else 0)/((Fintype.card L:ℝ)+1) := by
      field_simp
    rw [h,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    split <;> constructor <;> linarith
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  rw [Side.direct,abs_le]
  constructor
  · rw [← log_exp (-1)]
    apply log_le_log (exp_pos _)
    apply le_trans _ hr.1
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  · rw [← log_exp 1]
    apply log_le_log (by linarith [hr.1])
    linarith [hr.2]

/-- The same channel with one of its own outputs as the baseline. -/
def rebase (W : Side L Y) (a : L) : Side L Y where
  kernel := W.kernel
  base := W.kernel a
  positive := W.positive
  full := W.positive a

omit [Nonempty L] [DecidableEq L] in
theorem rebase_direct (W : Side L Y) (a : L) {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ a b y, (W.kernel a).weight y ≤ D*(W.kernel b).weight y) (x : L) (y : Y) :
    |(rebase W a).direct x y| ≤ log D := by
  have hp : 0 < D := zero_lt_one.trans_le hD
  have h₁ := W.positive x y
  have h₂ := W.positive a y
  change |log ((W.kernel x).weight y/(W.kernel a).weight y)| ≤ _
  rw [abs_le]
  constructor
  · rw [← log_inv]
    apply log_le_log (by positivity)
    rw [inv_le_comm₀ hp (by positivity),inv_div,div_le_iff₀ h₁]
    exact h a x y
  · apply log_le_log (by positivity)
    rw [div_le_iff₀ h₂]
    exact h x a y

end Tails

namespace Side
open Tails Pin Real Astra.Binary MarkFlow
variable {L Y Z : Type*} [Fintype L] [Fintype Y] [Fintype Z] {n : ℕ} (W : Side L Y) (M : SBM L)
  {t b d D : ℝ}

/-- The variance proxy per vertex and the range of the parameters. -/
def noiseRate (t b d D : ℝ) := SBM.expRate t b (2*(D+GraphKL.width d b))
def noiseRange (b d D : ℝ) := 1/(2*(D+GraphKL.width d b))

theorem data_light (hn : 0 < (n:ℝ)) (hd : 0 < d) (hd' : d ≤ 1) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hD : 0 < D) (h : ∀ a y, |W.direct a y| ≤ D) :
    Light (M.iid n) (W.data M sm (fun a i => (hw a i).2)) (n*noiseRate t b d D)
      (noiseRange b d D) := by
  intro u hu
  have hc : 0 < 2*(D+GraphKL.width d b) := by
    have := GraphKL.width_pos hd sm.hpos
    positivity
  let A := W.data M sm (fun a i => (hw a i).2)
  have h₁ := (W.decorated M).joint_exp hn sm (fun a i => (hw a.1 i.1).2) hc
    (W.data_changes M hd hd' sm hw hD h (M.iid n)) (u := u)
    ((mul_le_mul_of_nonneg_right hu hc.le).trans_eq (by
      unfold noiseRange
      rw [one_div,inv_mul_cancel₀ hc.ne']))
  have h₂ : ((W.decorated M).joint n t).expect (fun z => A.score (M.iid n) (marks z)) =
      A.info (M.iid n) := W.data_mean M sm (fun a i => (hw a i).2) _
  rw [h₂] at h₁
  exact (W.data_mean M sm (fun a i => (hw a i).2)
    fun y => exp (u*(A.score (M.iid n) y-A.info (M.iid n)))).symm.trans_le h₁

theorem rate_mono {T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hb : 0 < b) (hd : 0 < d) (hD : 0 ≤ D) :
    noiseRate t b d D ≤ noiseRate T b d D := by
  have := GraphKL.width_pos hd hb
  unfold noiseRate SBM.expRate
  gcongr

/-- A layer of marks can be split off the channel. -/
def layer (V : Side L Z) (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    ((W.data M sm hu).append (V.column n)).Iso ((W.append V).data M sm hu) :=
  (Iso.rotate (W.column n) (M.network sm hu) (V.column n)).trans
    ((W.column_append V n).prod (Iso.refl (M.network sm hu)))

theorem data_graph (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (F : Eval (Labels n L)) :
    W.fullEval M t F = condition (W.data M sm hu).kernel F (M.iid n) :=
  (append_condition (W.column n) (M.network sm hu) (M.iid n) F).symm

theorem data_price (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) : W.graphPrice M t Q = (W.data M sm hu).info Q := by
  rw [graphPrice,data,append_info,M.network_info]

end Side
end Visibility

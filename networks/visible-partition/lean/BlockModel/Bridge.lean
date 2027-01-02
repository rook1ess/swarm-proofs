module
public import BlockModel.Definitions
public import VisiblePartition.Graphs
public import Astra.Main

/-!
# The network of the statement and that of the proof

Probabilities, accuracies and relative entropies of the statement at the mean degree `d` are those
of the proof at the density `shift n d = d * n / (n - 1)`.
-/

@[expose] public section
noncomputable section
namespace BlockModel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat
open Astra (FiniteLaw Edge clip coin Controls Sym)
open VisiblePartition

/-- The model of the proof. -/
def sym (q : ℕ) {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam < 1) : Sym (Fin q) := ⟨lam, h₀, h₁⟩

section network
variable {q n : ℕ} [Nontrivial (Fin q)] {lam d : ℝ} (h₀ : 0 < lam) (h₁ : lam < 1)

omit [Nontrivial (Fin q)] in
theorem qreal_eq : Astra.qreal (Fin q) = q := by simp [Astra.qreal]

theorem kernel_eq (a b : Fin q) : (sym q h₀ h₁).model.kernel a b =
    1 + lam * ((if a = b then (q : ℝ) else 0) - 1) := by
  change 1 + lam * ((if a = b then Astra.qreal (Fin q) else 0) - 1) = _
  rw [qreal_eq]

theorem joint_eq (hn : 2 ≤ n) (hd : 0 ≤ d) (σ : Fin n → Fin q) (G : SimpleGraph (Fin n)) :
    joint q n lam d σ G =
      ((sym q h₀ h₁).model.joint n (shift n d)).weight (σ, enc n G) := by
  have hp : (1 / q : ℝ) = (Fintype.card (Fin q) : ℝ)⁻¹ := by rw [Fintype.card_fin, one_div]
  have he (a b : Fin q) : edge q n lam d a b =
      clip (shift n d * (sym q h₀ h₁).model.kernel a b / n) := by
    unfold edge
    rw [← kernel_eq h₀ h₁]
    exact clip_shift hn (mul_nonneg hd ((sym q h₀ h₁).model.positive a b).le)
  unfold joint
  rw [prod_pairs fun i j => if G.Adj i j then edge q n lam d (σ i) (σ j)
    else 1 - edge q n lam d (σ i) (σ j), hp]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun e _ => factor_eq G e (he _ _))

theorem law_eq (hn : 2 ≤ n) (hd : 0 ≤ d) (G : SimpleGraph (Fin n)) :
    ∑ σ, joint q n lam d σ G = ((sym q h₀ h₁).model.law n (shift n d)).weight (enc n G) :=
  Finset.sum_congr rfl fun σ _ => joint_eq h₀ h₁ hn hd σ G

theorem divergence_eq (hn : 2 ≤ n) (hd : 0 < d) (hn' : d < n - 1) :
    divergence q n lam d = (sym q h₀ h₁).D n (shift n d) := by
  unfold Astra.Sym.D divergence
  rw [Astra.Model.entropy_formula _ _ _ fun g => Astra.Binary.null_pos (shift_unit hn hd hn') g]
  congr 1
  have e (G : SimpleGraph (Fin n)) : null n d G =
      Astra.Binary.nullMass (Edge n) (shift n d / n) (enc n G) := null_mass hn hd.le G
  simp only [law_eq h₀ h₁ hn hd.le, e]
  exact (enc n).sum_comp fun g => ((sym q h₀ h₁).model.law n (shift n d)).weight g *
    Real.log (((sym q h₀ h₁).model.law n (shift n d)).weight g /
      Astra.Binary.nullMass (Edge n) (shift n d / n) g)

/-! ### Estimators -/

variable [NeZero n]

omit [Nontrivial (Fin q)] in
theorem agreement_eq (σ τ : Fin n → Fin q) (π : Equiv.Perm (Fin q)) :
    Astra.agreement (FiniteLaw.uniform (Fin n)) σ τ π = (#{i | σ i = π (τ i)} : ℝ) / n := by
  unfold Astra.agreement
  rw [FiniteLaw.expect_uniform, Fintype.card_fin, Finset.natCast_card_filter]

omit [Nontrivial (Fin q)] in
theorem accuracy_eq (σ τ : Fin n → Fin q) :
    accuracy σ τ = Astra.accuracy (FiniteLaw.uniform (Fin n)) σ τ := by
  unfold accuracy
  simp only [← agreement_eq]
  refine le_antisymm (ciSup_le fun π => Astra.agreement_le _ _ _ π) ?_
  exact le_ciSup (f := fun π => Astra.agreement (FiniteLaw.uniform (Fin n)) σ τ π)
    (Set.finite_range _).bddAbove (Astra.bestPerm _ σ τ)

/-- An estimator as a function of the graph of the proof. -/
def ofEst (T : Estimator q n) : Astra.Estimator n (Fin q) := fun g => T ((enc n).symm g)

/-- An estimator of the proof as a function of the network. -/
def toEst (f : Astra.Estimator n (Fin q)) : Estimator q n := fun G => f (enc n G)

omit [Nontrivial (Fin q)] [NeZero n] in
theorem of_toEst (f : Astra.Estimator n (Fin q)) : ofEst (toEst f) = f := by
  funext g
  simp [ofEst, toEst]

theorem success_eq (hn : 2 ≤ n) (hd : 0 ≤ d) (η : ℝ) (T : Estimator q n) :
    success q n lam d η T = (sym q h₀ h₁).prob (shift n d) η (ofEst T) := by
  rw [Astra.Sym.prob_eq]
  unfold success FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_graphs]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [joint_eq h₀ h₁ hn hd, Equiv.apply_symm_apply, accuracy_eq]
  change _ = _ * (if 1 / Astra.qreal (Fin q) + η ≤
    Astra.accuracy (FiniteLaw.uniform (Fin n)) σ (T ((enc n).symm g)) then 1 else 0)
  rw [qreal_eq]
  split_ifs <;> simp

theorem best_eq (hn : 2 ≤ n) (hd : 0 ≤ d) (η : ℝ) :
    best q lam d η n = (sym q h₀ h₁).opt n (shift n d) η := by
  have : Nonempty (Estimator q n) := ⟨fun _ _ => Classical.arbitrary _⟩
  unfold best
  simp only [success_eq h₀ h₁ hn hd]
  refine le_antisymm (ciSup_le fun T => Astra.Sym.prob_le _ _ _ _) ?_
  refine le_ciSup_of_le ⟨1, ?_⟩ (toEst ((sym q h₀ h₁).best n (shift n d) η)) ?_
  · rintro _ ⟨T, rfl⟩
    exact ((sym q h₀ h₁).prob_unit _ _ _).2
  · rw [of_toEst]
    exact le_rfl

end network

/-! ### Two nearby densities -/

section transfer
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)

omit [Nontrivial L] in
theorem win_unit {V : Type*} [Fintype V] (m : FiniteLaw V) (δ : ℝ) (x y : V → L) :
    Astra.win m δ x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Astra.win
  split <;> simp

theorem lose_eq {n : ℕ} [NeZero n] (t δ : ℝ) (f : Astra.Estimator n L) :
    (S.model.joint n t).expect (fun z =>
      1 - Astra.win (FiniteLaw.uniform (Fin n)) δ z.1 (f z.2)) = 1 - S.prob t δ f := by
  rw [FiniteLaw.expect_sub, FiniteLaw.expect_const, S.prob_eq]

theorem opt_controls {n : ℕ} [NeZero n] {s t C : ℝ} (hC : 0 < C)
    (hc : Controls (S.model.joint n s) (S.model.joint n t) C) (δ : ℝ) :
    S.opt n t δ ^ 2 ≤ C * S.opt n s δ ∧ (1 - S.opt n t δ) ^ 2 ≤ C * (1 - S.opt n s δ) := by
  constructor
  · have h := hc (fun z => Astra.win (FiniteLaw.uniform (Fin n)) δ z.1 (S.best n t δ z.2))
      fun z => win_unit _ _ _ _
    rw [← S.prob_eq, ← S.prob_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (S.prob_le s δ _) hC.le)
  · have h := hc (fun z => 1 - Astra.win (FiniteLaw.uniform (Fin n)) δ z.1 (S.best n s δ z.2))
      fun z => ⟨sub_nonneg.mpr (win_unit _ _ _ _).2, sub_le_self _ (win_unit _ _ _ _).1⟩
    rw [lose_eq, lose_eq] at h
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (S.opt_unit _ _ _).2)
      (sub_le_sub_left (S.prob_le t δ (S.best n s δ)) 1) 2).trans h

end transfer
end BlockModel

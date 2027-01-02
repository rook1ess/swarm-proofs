module
public import Visibility.RateSift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
A layer of marks that are erased independently is a mean over the set of marks
that are on. Layers can be seen one after the other.
-/
namespace Inside
open Pin Twin Astra.Binary MarkFlow
universe u v

section gates
variable {L : Type u} {Y : Type v} [Fintype L] [Fintype Y] {n : ℕ}

/-- The output of an erased mark at one vertex. -/
def erase (g : Bool × Y) : Y ⊕ Unit := if g.1 then .inl g.2 else .inr ()

def noise (W : Side L Y) (g : Bool × Y) : ℝ := if g.1 then 1 else W.base.weight g.2

open scoped Classical in
omit [Fintype L] in
theorem noise_sum (W : Side L Y) (o : Y ⊕ Unit) :
    ∑ g : Bool × Y, noise W g*(if erase g = o then 1 else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,noise,erase,ite_true,Bool.false_eq_true,ite_false,one_mul]
  cases o with
  | inl y => simp
  | inr x =>
    cases x
    simpa using W.base.total

theorem coin_value {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) :
    (coin (1*p)).weight b = if b then p else 1-p := by
  rw [one_mul]
  unfold coin
  have hc : clip p = p := clip_eq hp.1.le hp.2.le
  cases b <;> simp [hc]

omit [Fintype L] in
theorem erase_weight (W : Side L Y) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (a : L) (b : Bool) (y : Y) :
    (coin (1*p)).weight b*(if b then W.kernel a else W.base).weight y =
      noise W (b,y)*((gate W hp).kernel a).weight (erase (b,y)) := by
  rw [coin_value hp]
  cases b
  · simp only [Bool.false_eq_true,ite_false,noise,erase]
    change (1-p)*W.base.weight y = W.base.weight y*(1-p)
    ring
  · simp only [ite_true,noise,erase,one_mul]
    rfl

/-- Erased marks are a mean over the set of marks that are on. -/
theorem gate_coins (W : Side L Y) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval (Labels n L))
    (P : FiniteLaw (Labels n L)) : condition ((gate W hp).column n).kernel F P =
      sift (fun j : Fin n => W.atLabel j) p F P := by
  classical
  let K₂ := ((gate W hp).column n).kernel
  let G := fun o : Fin n → Y ⊕ Unit => (P.output K₂).weight o*F (P.posterior K₂ o)
  let c := fun (B : Obs (Fin n)) (z : Fin n → Y) => ∏ j, noise W (B j,z j)
  let o := fun (B : Obs (Fin n)) (z : Fin n → Y) (j : Fin n) => erase (B j,z j)
  have hc (B : Obs (Fin n)) (z : Fin n → Y) : 0 < c B z := by
    refine Finset.prod_pos fun j _ => ?_
    unfold noise
    split
    · exact one_pos
    · exact W.full _
  have hk (B : Obs (Fin n)) (z : Fin n → Y) (x : Labels n L) :
      (coins fun _ : Fin n => p).weight B*((shown (fun j : Fin n => W.atLabel j) B).kernel x).weight z =
        c B z*(K₂ x).weight (o B z) := by
    change (∏ j, (coin (1*p)).weight (B j))*(∏ j, (if B j then (W.atLabel j).kernel x
      else (W.atLabel j).base).weight (z j)) =
      (∏ j, noise W (B j,z j))*∏ j, ((gate W hp).kernel (x j)).weight (erase (B j,z j))
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => erase_weight W hp (x j) (B j) (z j)
  have hs (B : Obs (Fin n)) (z : Fin n → Y) : (coins fun _ : Fin n => p).weight B*
      ((P.output (shown (fun j : Fin n => W.atLabel j) B).kernel).weight z*
        F (P.posterior (shown (fun j : Fin n => W.atLabel j) B).kernel z)) = c B z*G (o B z) := by
    have hB : 0 < (coins fun _ : Fin n => p).weight B := coins_positive (fun _ => hp) B
    have h₁ : (coins fun _ : Fin n => p).weight B*
        (P.output (shown (fun j : Fin n => W.atLabel j) B).kernel).weight z =
        c B z*(P.output K₂).weight (o B z) := by
      change _*P.expect _ = _*P.expect _
      rw [← expect_mul_left,← expect_mul_left]
      exact expect_congr _ fun x => hk B z x
    have h₂ : P.posterior (shown (fun j : Fin n => W.atLabel j) B).kernel z =
        P.posterior K₂ (o B z) := by
      apply posterior_scale P (c := c B z/(coins fun _ : Fin n => p).weight B)
        (div_pos (hc B z) hB).ne'
      intro x
      rw [div_mul_eq_mul_div,← hk,mul_div_cancel_left₀ _ hB.ne']
    rw [← mul_assoc,h₁,h₂,mul_assoc]
  have hf (r : Fin n → Y ⊕ Unit) :
      ∑ B : Obs (Fin n), ∑ z : Fin n → Y, c B z*(if o B z = r then 1 else 0) = 1 := by
    have h₁ : ∑ x : Fin n → Bool × Y, ∏ j, noise W (x j)*(if erase (x j) = r j then 1 else 0) =
        1 := by
      have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Bool × Y)))
        fun j g => noise W g*(if erase g = r j then 1 else 0)
      rw [Fintype.piFinset_univ] at h
      rw [← h]
      exact Finset.prod_eq_one fun j _ => noise_sum W (r j)
    refine Eq.trans ?_ h₁
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool)
      (fun _ => Y)).symm _ _ fun z => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_boole]
    split_ifs with e₁ e₂ e₂
    · rfl
    · exact absurd (fun j => congrFun e₁ j) e₂
    · exact absurd (funext e₂) e₁
    · rfl
  symm
  unfold sift condition
  change ∑ B, (coins fun _ : Fin n => p).weight B*∑ z, _ = ∑ r, G r
  simp only [Finset.mul_sum,hs]
  calc
    _ = ∑ B : Obs (Fin n), ∑ z : Fin n → Y, ∑ r, c B z*(if o B z = r then 1 else 0)*G r := by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (o B z) (fun r _ hr => by simp [hr.symm]) (by simp)]
      simp
    _ = ∑ B : Obs (Fin n), ∑ r, ∑ z : Fin n → Y, c B z*(if o B z = r then 1 else 0)*G r :=
      Finset.sum_congr rfl fun B _ => Finset.sum_comm
    _ = ∑ r, ∑ B : Obs (Fin n), ∑ z : Fin n → Y, c B z*(if o B z = r then 1 else 0)*G r :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [← Finset.sum_mul,hf,one_mul]

end gates

section layers
variable {L : Type u} [Fintype L] {n : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- A further channel at every vertex can be seen after all other data. -/
theorem full_layer (U : Side L Y) (H : Side L Z) (M : SBM L) (t : ℝ) (F : Eval (Labels n L)) :
    (U.append H).fullEval M t F = U.fullEval M t (condition (H.column n).kernel F) := by
  unfold Side.fullEval
  rw [← (U.column_append H n).condition_eq,Side.append_condition]
  congr 1
  funext P
  exact condition_comm _ _ _ _

theorem full_gate (U : Side L Y) (H : Side L Z) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (M : SBM L)
    (t : ℝ) (F : Eval (Labels n L)) : (U.append (gate H hp)).fullEval M t F =
      U.fullEval M t (sift (fun j : Fin n => H.atLabel j) p F) := by
  rw [full_layer]
  congr 1
  funext P
  exact gate_coins H hp F P

theorem full_meanfn (U : Side L Y) (M : SBM L) (t : ℝ) :
    Mean fun F : Eval (Labels n L) => U.fullEval M t F where
  mono h := U.full_mono M t h
  add F G := U.full_add M t F G
  mul r F := U.full_mul M t r F

end layers
end Inside
end Visibility

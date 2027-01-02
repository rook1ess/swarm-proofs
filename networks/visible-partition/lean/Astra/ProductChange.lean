module

public import Astra.Concentration
public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function Binary

variable {I : Type*} [Fintype I] [DecidableEq I] {p q D : I → ℝ} {f : Obs I → ℝ}

theorem compare_aux (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset I) (hf : Osc f D) (hs : OnCoords f s) :
    |(pi fun i => coin (p i)).expect f - (pi fun i => coin (q i)).expect f| ≤
      ∑ i ∈ s, |p i - q i| * D i := by
  let P := fun i => coin (p i)
  let Q := fun i => coin (q i)
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f (fun _ => false) := funext fun x => hs x _ (by simp)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← average_invariant P i, ← average_invariant Q i]
    have hh := ih (osc_avg Q i hf) (coords_avg Q hs)
    apply (abs_sub_le _ ((pi P).expect (average Q i f)) _).trans
    apply add_le_add _ hh
    rw [← expect_sub]
    apply abs_expect_le
    intro x
    have h : average P i f x - average Q i f x =
        (p i - q i) * (f (update x i true) - f (update x i false)) := by
      simp only [average, P, Q, coin_mean (hp i), coin_mean (hq i)]
      ring
    rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ _ _ _) (abs_nonneg _)

theorem compare_products (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hf : Osc f D) :
    |(pi fun i => coin (p i)).expect f - (pi fun i => coin (q i)).expect f| ≤
      ∑ i, |p i-q i| * D i :=
  compare_aux hp hq Finset.univ hf (fun _ _ h => congrArg f
    (funext fun i => h i (Finset.mem_univ _)))

theorem trial_variance {w : I → ℝ} {t h d : ℝ} (s : Small t h)
    (hw : ∀ i, w i ∈ Set.Ioc (0 : ℝ) h) (hf : Osc f (fun _ => d)) :
    (trial w t).covariance f f ≤ (Fintype.card I : ℝ) * (t*h*d^2) := by
  apply (variance_bound (fun i => coin (t*w i)) (fun _ => false) hf).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hv : t*w i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg s.pos.le (hw i).1.le, (s.bound (hw i).2).trans (by norm_num)⟩
  rw [coin_mean hv]
  simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i).2 s.pos.le) (sq_nonneg _)

theorem abs_star {n : ℕ} {L : Type*} [Fintype L] (M : Model L)
    {h : ℝ} (hw : Bounded (M.weights n) h) (hh : 0 < h)
    (x : Labels n L) (i : Fin n) (a b : L) :
    (∑ e, |M.weights n (update x i a) e - M.weights n (update x i b) e|) ≤
      (n : ℝ)*h := by
  let z := fun j : Fin n => if i = j then h else 0
  have hz (j) : 0 ≤ z j := by unfold z; split <;> first | exact hh.le | exact le_rfl
  have hb (e : Edge n) :
      |M.weights n (update x i a) e - M.weights n (update x i b) e| ≤ z e.val.1 + z e.val.2 := by
    have ha := hw (update x i a) e
    have hb' := hw (update x i b) e
    have hd : |M.weights n (update x i a) e - M.weights n (update x i b) e| ≤ h :=
      abs_le.mpr ⟨by linarith [ha.1,hb'.2],by linarith [ha.2,hb'.1]⟩
    by_cases h₁ : e.val.1 = i
    · exact hd.trans (by simp [h₁, show z i = h by simp [z], hz])
    by_cases h₂ : e.val.2 = i
    · exact hd.trans (by simp [h₂, show z i = h by simp [z], hz])
    simp only [Model.weights, update_of_ne h₁, update_of_ne h₂, sub_self, abs_zero]
    exact add_nonneg (hz _) (hz _)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun e _ => hb e)).trans
  have he := edge_sum (fun j k => z j+z k) (fun j k => add_comm _ _)
  have hd : ∑ j, z j = h := by simp [z]
  have hs : (∑ j, ∑ k, (z j + z k)) = (n : ℝ)*h + (n : ℝ)*h := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hd]
  rw [hs] at he
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => add_nonneg (hz j) (hz j))]

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
variable {n : ℕ} [NeZero n] {t d : ℝ} {F : Graph n → ℝ}

theorem label_osc (s : Small (t/n) S.upper) (hd : 0 ≤ d) (hf : Osc F (fun _ => d)) :
    Osc (fun x => (S.model.channel t x).expect F) (fun _ => t*S.upper*d) := by
  intro x i a b
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Model.channel_eq]
  have hv (y : Labels n L) (e : Edge n) := Set.Ioo_subset_Icc_self (valid s (S.bounded n) y e)
  apply (compare_products (hv (update x i a)) (hv (update x i b)) hf).trans
  simp only [← mul_sub, abs_mul, abs_of_pos s.pos, ← Finset.mul_sum, ← Finset.sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_star S.model (S.bounded n) s.hpos x i a b) s.pos.le) hd)
  exact le_of_eq (by field_simp)

theorem joint_variance (s : Small (t/n) S.upper) (hd : 0 ≤ d) (hf : Osc F (fun _ => d)) :
    (S.model.joint n t).covariance (fun z => F z.2) (fun z => F z.2) ≤
      (n : ℝ) * (t*S.upper*d^2 + (t*S.upper*d)^2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Model.joint, variance_bind, mul_add]
  apply add_le_add
  · apply le_trans _ ((S.model.iid n).expect_const _).le
    refine expect_mono _ fun x => ?_
    rw [Model.channel_eq]
    apply (trial_variance s (S.bounded n x) hf).trans
    apply le_trans (mul_le_mul_of_nonneg_right (edge_count n)
      (mul_nonneg (mul_nonneg s.pos.le s.hpos.le) (sq_nonneg d)))
    exact le_of_eq (by field_simp)
  · have h := variance_coarse (fun _ => S.model.prior) (S.label_osc s hd hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h

end Sym
end Astra

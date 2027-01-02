module
public import Visibility.TailsTests
public import Visibility.RateLayers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Functionals that grow in the mean with the data carry tests from a network with
thick layers to one with thinner layers. Together with the lower tail of the
information about the classes this gives the statement used by the hidden part. -/

set_option linter.unusedSectionVars false

namespace Inside
open MeasureTheory SBM MarkFlow Pin
open Visibility.Star (eval eval_cont)
universe u v

section grows
variable {X : Type*} [Fintype X]

/-- A functional of the posterior whose mean does not fall under more data. -/
def Grows (Φ : Eval X) : Prop :=
  ∀ {Y : Type u} [Fintype Y] (K : X → FiniteLaw Y) (P : FiniteLaw X), Φ P ≤ condition K Φ P

theorem Grows.seen {Φ : Eval X} (h : Grows.{u} Φ) {Z : Type*} [Fintype Z]
    (R : X → FiniteLaw Z) : Grows.{u} (condition R Φ) := by
  intro Y _ K P
  rw [condition_comm]
  exact expect_mono _ fun _ => h K _

theorem Grows.excess {F : Eval X} (h : Grows.{u} F) (c : ℝ) :
    Grows.{u} fun P => max 0 (F P-c) := by
  intro Y _ K P
  apply max_le
  · exact expect_nonneg _ fun _ => le_max_left _ _
  · have h₁ : condition K F P-c = condition K (fun Q => F Q-c) P := by
      unfold condition
      rw [expect_sub,expect_const]
    have h₂ : condition K (fun Q => F Q-c) P ≤ condition K (fun Q => max 0 (F Q-c)) P :=
      expect_mono _ fun _ => le_max_right _ _
    linarith [h K P]

end grows

variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  [Nonempty C] {M : SBM L} {π : Grouping L C} {a : Law L} {n : ℕ} {t : ℝ}

/-- The tested network has more data than one with thinner layers. -/
theorem thinner {Φ : Eval (Labels n L)} (h : Grows.{u} Φ) {Y : Type v} [Fintype Y] (W : Side L Y)
    {u w z δ : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (hzu : z ≤ u) (hδw : δ ≤ w) :
    ((W.append (gate (Side.classNoise π) hz)).append (gate noisy hδ)).fullEval M t Φ ≤
      (tested π W hu hw).fullEval M t Φ := by
  let G := Side.classNoise π
  let Ψ := condition ((gate (noisy : Side L L) hw).column n).kernel Φ
  have hΨ : Grows.{u} Ψ := h.seen _
  calc
    _ = (W.append (gate G hz)).fullEval M t
        (sift (fun j : Fin n => (noisy : Side L L).atLabel j) δ Φ) := full_gate _ _ hδ M t Φ
    _ ≤ (W.append (gate G hz)).fullEval M t
        (sift (fun j : Fin n => (noisy : Side L L).atLabel j) w Φ) :=
      sift_monotone _ (full_meanfn _ M t) (fun _ P => h _ P) hδ hw hδw
    _ = (W.append (gate G hz)).fullEval M t Ψ := by
      rw [← full_gate _ _ hw M t Φ,full_layer]
    _ = W.fullEval M t (sift (fun j : Fin n => G.atLabel j) z Ψ) := full_gate _ _ hz M t Ψ
    _ ≤ W.fullEval M t (sift (fun j : Fin n => G.atLabel j) u Ψ) :=
      sift_monotone _ (full_meanfn W M t) (fun _ P => hΨ _ P) hz hu hzu
    _ = (W.append (gate G hu)).fullEval M t Ψ := (full_gate _ _ hu M t Ψ).symm
    _ ≤ ((W.append (gate G hu)).append (gate G hu)).fullEval M t Ψ := by
      rw [full_layer (W.append (gate G hu))]
      exact Side.full_mono _ _ _ fun P => hΨ _ P
    _ ≤ (((W.append (gate G hu)).append (gate G hu)).append (gate G hu)).fullEval M t Ψ := by
      rw [full_layer ((W.append (gate G hu)).append (gate G hu))]
      exact Side.full_mono _ _ _ fun P => hΨ _ P
    _ = _ := (full_layer _ _ M t Φ).symm

/-- A rare excess in the tested network is rare with thinner layers. -/
theorem test_transfer [NeZero n] {f : C(Msg L,ℝ)} (hf : Supported f) {ε p : ℝ} (hε : 0 < ε)
    {Y : Type v} [Fintype Y] (W : Side L Y)
    {u w z δ : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hδ : δ ∈ Set.Ioo (0:ℝ) 1) (hzu : z ≤ u) (hδw : δ ≤ w)
    (h : (tested π W hu hw).fullEval M t (hit fun P : FiniteLaw (Labels n L) =>
      eval f a+ε ≤ eval f (emp P)) ≤ p) :
    ((W.append (gate (Side.classNoise π) hz)).append (gate noisy hδ)).fullEval M t
      (hit fun P : FiniteLaw (Labels n L) => eval f a+2*ε ≤ eval f (emp P)) ≤ 2*‖f‖/ε*p := by
  let N := (W.append (gate (Side.classNoise π) hz)).append (gate noisy hδ)
  let Φ : Eval (Labels n L) := fun P => max 0 (eval f (emp P)-(eval f a+ε))
  have hg : Grows.{u} Φ := Grows.excess (fun K P => Tails.emp_jensen K P hf) _
  have h₁ : N.fullEval M t (hit fun P : FiniteLaw (Labels n L) =>
      eval f a+2*ε ≤ eval f (emp P)) ≤ N.fullEval M t fun P => 1/ε*Φ P := by
    apply Side.full_mono
    intro P
    have hΦ : 0 ≤ Φ P := le_max_left _ _
    change hit (fun P : FiniteLaw (Labels n L) => eval f a+2*ε ≤ eval f (emp P)) P ≤ 1/ε*Φ P
    unfold hit
    split
    · rename_i hx
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hε,one_mul]
      exact le_trans (by linarith) (le_max_right _ _)
    · positivity
  have h₂ : (tested π W hu hw).fullEval M t Φ ≤ (tested π W hu hw).fullEval M t
      fun P => 2*‖f‖*hit (fun P : FiniteLaw (Labels n L) => eval f a+ε ≤ eval f (emp P)) P := by
    apply Side.full_mono
    intro P
    change Φ P ≤ 2*‖f‖*hit (fun P : FiniteLaw (Labels n L) => eval f a+ε ≤ eval f (emp P)) P
    unfold hit
    split
    · rw [mul_one]
      have e₁ := (abs_le.mp (ReplicaMetric.eval_absolute f (emp P))).2
      have e₂ := (abs_le.mp (ReplicaMetric.eval_absolute f a)).1
      exact max_le (by positivity) (by linarith)
    · rename_i hx
      rw [mul_zero]
      exact max_le le_rfl (by linarith)
  rw [(full_meanfn N M t).mul] at h₁
  rw [(full_meanfn (tested π W hu hw) M t).mul] at h₂
  have h₃ := thinner (M := M) (π := π) (t := t) hg W hu hw hz hδ hzu hδw
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*‖f‖))
  refine h₁.trans ((mul_le_mul_of_nonneg_left (h₃.trans h₄) (by positivity)).trans_eq ?_)
  ring

/-- Suitable convex tests force the empirical law to be near the limit law. -/
theorem near_limit (hp : M.HasPrior a) (ha : Classy M π a) (s : ℝ) :
    NearLimit.{u,v} M π a s := by
  classical
  intro G η hη
  obtain ⟨R,f,ε,hf,hε,hnear⟩ := tests_near hp ha G hη
  refine ⟨R,f,ε,hf,hε,?_⟩
  intro u w hu hw K D
  obtain ⟨c,hc,hlow⟩ := M.class_lower π (T := max s 1) (D := max D 1) (ε := ε) (r := u/2)
    (zero_lt_one.trans_le (le_max_right _ _)) (le_max_right _ _) hε (half_pos hu.1)
  have hB₀ : 0 ≤ ∑ r, 2*‖f r‖/ε*|K| := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(∑ r, 2*‖f r‖/ε*|K|)+1/c,by positivity,?_⟩
  filter_upwards [hlow,eventually_gt_atTop 0] with n hn hn₀ _ t ht Y _ W hW hmean htest z δ hz hδ
    huz hzu hδw
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  let H := Side.classNoise π
  let N := (W.append (gate H hz)).append (gate noisy hδ)
  let m := W.fullEval M (n := n) t fun P => H.average (emp P)
  let bad : Fin R → Eval (Labels n L) := fun r =>
    hit fun P => eval (f r) a+2*ε ≤ eval (f r) (emp P)
  let low : Eval (Labels n L) := hit fun P => H.average (emp P) ≤ m-ε
  have hW' : W.Ratio (max D 1) := fun x y o => (hW x y o).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (W.positive y o).le)
  have h₁ : N.fullEval M t low ≤ 1/c/n := by
    refine (hn t ⟨ht.1,ht.2.trans (le_max_left _ _)⟩ W (gate noisy hδ) hW' hz huz).trans ?_
    have hx : 0 < c*n := mul_pos hc hnr
    rw [Real.exp_neg,div_div,one_div]
    exact inv_anti₀ hx (by linarith [Real.add_one_le_exp (c*n)])
  have h₂ (r : Fin R) : N.fullEval M t (bad r) ≤ 2*‖f r‖/ε*|K|/n := by
    have h := test_transfer (hf r) hε W hu hw hz hδ hzu hδw (htest r)
    have e : 2*‖f r‖/ε*|K|/n = 2*‖f r‖/ε*(|K|/n) := mul_div_assoc _ _ _
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_abs_self K) hnr.le) (by positivity))
  have h₃ : N.fullEval M t (hit fun P : FiniteLaw (Labels n L) => ¬Near M π a G η (emp P)) ≤
      N.fullEval M t fun P => (∑ r, bad r P)+low P := by
    apply Side.full_mono
    intro P
    have hb (r : Fin R) : 0 ≤ bad r P := (hit_mem _ _).1
    have hl : 0 ≤ low P := (hit_mem _ _).1
    have hs : 0 ≤ ∑ r, bad r P := Finset.sum_nonneg fun r _ => hb r
    change hit (fun P : FiniteLaw (Labels n L) => ¬Near M π a G η (emp P)) P ≤ _
    unfold hit
    split
    · rename_i hx
      by_contra! hlt
      apply hx
      have hl' : ¬H.average (emp P) ≤ m-ε := by
        intro h
        have : low P = 1 := ite_eq_left h
        linarith
      refine hnear (emp P) (fun r => ?_) (by linarith)
      by_contra! h
      have h₄ : bad r P = 1 := ite_eq_left h
      have h₅ : bad r P ≤ ∑ r, bad r P :=
        Finset.single_le_sum (f := fun r => bad r P) (fun r _ => hb r) (Finset.mem_univ r)
      linarith
    · linarith
  have hN := full_meanfn (n := n) N M t
  refine h₃.trans ((hN.add (fun P => ∑ r, bad r P) low).trans_le ?_)
  rw [add_div,Finset.sum_div]
  exact add_le_add ((hN.sum Finset.univ bad).trans_le (Finset.sum_le_sum fun r _ => h₂ r)) h₁

end Inside
end Visibility

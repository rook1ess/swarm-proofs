module

public import Astra.Accept

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Filter Topology

variable {L I : Type} [Fintype L] [Fintype I] {T : Msg L → Msg L}
    {δ A r b M : ℝ} {a : L → ℝ} {D : Evaluator L}

def BoundedEval (D : Evaluator L) (M : ℝ) :=
  ∀ f : Msg L → ℝ, Continuous f → (∀ u, |f u| ≤ 1) → |D f| ≤ M

def PrefixBound (D : Evaluator L) (T : Msg L → Msg L) (A b r : ℝ) :=
  ∀ {I : Type} [Fintype I] {j k : ℕ} {P : Msg L → FiniteLaw I},
    Prefix j P → ∀ f : I → Msg L → ℝ, (∀ i, SampleTest k (f i)) →
      |D (fun u => (P u).expect fun i => f i (T u))| ≤ A*b^j*r^k

theorem BoundedEval.prefix (hm : BoundedEval D M) (ht : Continuous T) (hM : 0 ≤ M)
    (hb : 1 ≤ b) (hr : 1 ≤ r) : PrefixBound D T M b r := by
  intro I _ j k P hp f hf
  apply (hm _ (hp.eval_cont ht hf) (fun u => (P u).abs_expect_le fun i =>
    (hf i).bound _)).trans
  have he := le_mul_of_one_le_right hM (one_le_pow₀ (n := j) hb)
  exact he.trans (le_mul_of_one_le_right (hM.trans he) (one_le_pow₀ hr))

def retryFactor (δ b r : ℝ) := (δ+(1-δ)*r)*b/r

theorem retry_pos (hs : δ ∈ Set.Ioo (0:ℝ) 1) (hb : 1 ≤ b) (hr : 1 ≤ r) :
    0 < retryFactor δ b r := by
  have := hs.1
  have := sub_pos.mpr hs.2
  unfold retryFactor; positivity

theorem Accept.improve (h : Accept T δ a) (hd : LinearEval D) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hp : PrefixBound D T M b r) (h0 : SampleBound D A b)
    {C : ℝ} (ha : A ≤ C) (hc : M*retryFactor δ b r ≤ C) :
    PrefixBound D T C b r := by
  intro J _ j k P hP f hf
  cases k with
  | zero =>
    have he i : f i = fun u => f i (T u) := by
      generalize hv : f i = g
      have hi := hf i; rw [hv] at hi
      cases hi; rfl
    have ht i : SampleTest 0 (fun u => f i (T u)) := (he i) ▸ hf i
    rw [pow_zero,mul_one]
    apply (h0 _ _ (hP 0 (fun i u => f i (T u)) ht)).trans
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  | succ k =>
    choose g hg he using fun i => (hf i).unpack
    let G (v : J × L) := g v.1 v.2
    let F (v : J × L) (u : Msg L) :=
      adjust δ a v.2 * G v u + (1-adjust δ a v.2)*f v.1 u
    have hG (v : J × L) : SampleTest k (G v) := hg _ _
    have hF (v : J × L) : SampleTest (k+1) (F v) :=
      (hG v).raise.combine (hf v.1) (h.adjusted v.2)
    let value (g : J × L → Msg L → ℝ) (u : Msg L) :=
      ((P u).bind fun _ => u.dist).expect fun i => g i (T u)
    have hv : (fun u => (P u).expect fun i => f i (T u)) = fun u =>
        δ*value G u + (1-δ)*value F u := by
      funext u
      unfold value
      rw [expect_bind,expect_bind,← expect_mul_left,← expect_mul_left,← expect_add]
      apply expect_congr
      intro i
      simp only [F,G,he]
      exact h.equation u (fun z => g i z (T u))
    rw [hv,hd _ _ (hP.input.eval_cont h.cont hG) (hP.input.eval_cont h.cont hF)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg h.range.1.le,abs_of_nonneg (sub_nonneg.mpr h.range.2.le)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hp hP.input G hG) h.range.1.le)
      (mul_le_mul_of_nonneg_left (hp hP.input F hF) (sub_nonneg.mpr h.range.2.le))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hc (by positivity : 0 ≤ b^j)) (by positivity : 0 ≤ r^(k+1)))
    have hr' := one_pos.trans_le hr
    unfold retryFactor
    rw [pow_succ,pow_succ]
    exact le_of_eq (by field_simp)

end Astra

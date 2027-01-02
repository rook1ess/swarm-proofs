module

public import Astra.Graph

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

/-- A one-direction bound on changes of probabilities. -/
def Controls {X : Type*} [Fintype X] (p q : FiniteLaw X) (B : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → q.expect f ^ 2 ≤ B * p.expect f

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem controls_of_ratio (p q : FiniteLaw X) (r : X → ℝ) (B : ℝ)
    (hr : ∀ x, q.weight x = p.weight x * r x)
    (hB : p.expect (fun x => r x ^ 2) ≤ B) : Controls p q B := by
  intro f hf
  have eq : q.expect f = p.expect (fun x => r x * f x) := by
    simp only [expect, hr, mul_assoc]
  rw [eq]
  apply (p.expect_mul_sq_le r f).trans
  have hf' := p.expect_mono (f := fun x => f x ^ 2) (g := f)
    fun x => by nlinarith [(hf x).1, (hf x).2]
  exact mul_le_mul hB hf' (p.expect_nonneg fun _ => sq_nonneg _)
    ((p.expect_nonneg fun _ => sq_nonneg _).trans hB)

theorem controls_bind (p : FiniteLaw X) (K H : X → FiniteLaw Y) (B : ℝ)
    (h : ∀ x, Controls (K x) (H x) B) : Controls (p.bind K) (p.bind H) B := by
  intro f hf
  rw [expect_bind, expect_bind, ← expect_mul_left]
  exact (p.sq_expect_le_expect_sq _).trans (p.expect_mono fun x =>
    h x (fun y => f (x,y)) (fun y => hf (x,y)))

def coinRatio (p q : ℝ) (b : Bool) := if b then q / p else (1-q)/(1-p)

theorem coin_ratio {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (coin q).weight b = (coin p).weight b * coinRatio p q b := by
  cases b <;> simp [coin, coinRatio, clip_eq hp.1.le hp.2.le, clip_eq hq.1 hq.2,
    mul_div_cancel₀ _ hp.1.ne', mul_div_cancel₀ _ (sub_pos.mpr hp.2).ne']

theorem coin_ratio_sq {p : ℝ} (q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (coin p).expect (fun b => coinRatio p q b ^ 2) =
      1 + (q-p)^2 / (p * (1-p)) := by
  rw [coin_mean ⟨hp.1.le, hp.2.le⟩]
  simp only [coinRatio, Bool.false_eq_true, ↓reduceIte]
  have h := hp.1.ne'
  have h' := (sub_pos.mpr hp.2).ne'
  field_simp
  ring

theorem product_controls [DecidableEq I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (B : ℝ) (hB : ∑ i, (q i-p i)^2 / (p i * (1-p i)) ≤ B) :
    Controls (pi fun i => coin (p i)) (pi fun i => coin (q i)) (Real.exp B) := by
  let r := fun i => coinRatio (p i) (q i)
  apply controls_of_ratio _ _ (fun x => ∏ i, r i (x i))
  · intro x
    simp only [pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => coin_ratio (hp i) (hq i) _
  · simp only [← Finset.prod_pow]
    rw [expect_pi_product _ (fun i b => r i b ^ 2)]
    calc
      _ ≤ ∏ i, Real.exp ((q i-p i)^2 / (p i * (1-p i))) := by
        refine Finset.prod_le_prod₀ (fun i _ => expect_nonneg _ fun _ => sq_nonneg _) ?_
        intro i _
        rw [show r i = coinRatio (p i) (q i) from rfl, coin_ratio_sq _ (hp i), add_comm]
        exact Real.add_one_le_exp _
      _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hB

theorem edge_count (n : ℕ) : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ)^2 := by
  have h := Fintype.card_subtype_le (fun z : Fin n × Fin n => z.1 < z.2)
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
  exact_mod_cast h

theorem sparse_cost {n t s w h : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hw : 0 < w) (hw' : w ≤ h) (hp : t*w/n ≤ 1/2) :
    (s*w/n - t*w/n)^2 / (t*w/n * (1 - t*w/n)) ≤ 2 * (s-t)^2 * h / (t*n) := by
  have h0 := div_pos (mul_pos ht hw) hn
  have hm : t*w/n * (1/2) ≤ t*w/n * (1-t*w/n) :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  calc
    _ ≤ (s*w/n - t*w/n)^2 / (t*w/n * (1/2)) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hm
    _ = 2 * (s-t)^2 * w / (t*n) := by field_simp
    _ ≤ _ := by gcongr

namespace Model
variable {L : Type*} [Fintype L] (M : Model L)

theorem local_controls {n : ℕ} {t s h A : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 0 < t) (hs : 0 ≤ s)
    (hh : ∀ a b, M.kernel a b ≤ h) (htn : 2*t*h ≤ n) (hsn : s*h ≤ n)
    (hA : (n : ℝ) * (s-t)^2 ≤ A) :
    Controls (M.joint n t) (M.joint n s) (Real.exp (2*A*h/t)) := by
  apply controls_bind
  intro x
  let w := fun e : Edge n => M.kernel (x e.val.1) (x e.val.2)
  have hw (e : Edge n) : 0 < w e := M.positive _ _
  have hw' (e : Edge n) : w e ≤ h := hh _ _
  have hp (e : Edge n) : t*w e/n ≤ 1/2 := by
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left (hw' e) ht.le]
  apply product_controls
  · intro e
    exact ⟨div_pos (mul_pos ht (hw e)) hn, (hp e).trans_lt (by norm_num)⟩
  · intro e
    exact ⟨div_nonneg (mul_nonneg hs (hw e).le) hn.le,
      (div_le_one hn).mpr ((mul_le_mul_of_nonneg_left (hw' e) hs).trans hsn)⟩
  · have hpos : 0 < h := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Fin n) by
        rw [Fintype.card_fin]; exact_mod_cast hn)
      exact (M.positive (x i) (x i)).trans_le (hh _ _)
    calc
      _ ≤ ∑ _e : Edge n, 2 * (s-t)^2 * h / (t*n) :=
        Finset.sum_le_sum fun e _ => sparse_cost hn ht (hw e) (hw' e) (hp e)
      _ = (Fintype.card (Edge n) : ℝ) * (2 * (s-t)^2 * h / (t*n)) := by simp
      _ ≤ (n : ℝ)^2 * (2 * (s-t)^2 * h / (t*n)) :=
        mul_le_mul_of_nonneg_right (edge_count n) (by positivity)
      _ = 2*((n : ℝ)*(s-t)^2)*h/t := by field_simp
      _ ≤ _ := by gcongr

end Model
end Astra

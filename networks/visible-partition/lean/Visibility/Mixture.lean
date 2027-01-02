module
public import Visibility.Refresh

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

variable {I X Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]

theorem output_assoc (p : FiniteLaw X) (K : X → FiniteLaw Y) (R : Y → FiniteLaw Z) :
    (p.output K).output R = p.output fun x => (K x).output R := by
  apply weights_ext
  intro z
  exact output_expect p K (fun y => (R y).weight z)

theorem controls_output (p q : FiniteLaw X) (R : X → FiniteLaw Y) {B : ℝ}
    (h : Controls p q B) : Controls (p.output R) (q.output R) B := by
  intro f hf
  rw [output_expect, output_expect]
  apply h
  intro x
  exact ⟨expect_nonneg _ fun y => (hf y).1,
    (expect_mono _ fun y => (hf y).2).trans_eq (expect_const _ _)⟩

theorem coin_refresh {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (coin q).output (refresh (coin p)) = coin ((p+q)/2) := by
  have hh : (p+q)/2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp.1,hq.1], by linarith [hp.2,hq.2]⟩
  apply weights_ext
  intro b
  change (coin q).expect (fun a => (refresh (coin p) a).weight b) = _
  rw [coin_mean hq]
  cases b <;> simp [refresh, coin, clip_eq hp.1 hp.2, clip_eq hh.1 hh.2] <;> ring

def toss (p : I → ℝ) := pi fun i => coin (p i)
def mix (m : FiniteLaw X) (q : X → I → ℝ) := m.output fun x => toss (q x)
def density (m : FiniteLaw X) (p : I → ℝ) (q : X → I → ℝ) (y : I → Bool) :=
  m.expect fun x => ∏ i, coinRatio (p i) (q x i) (y i)

variable (m : FiniteLaw X) {p : I → ℝ} {q : X → I → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ x i, q x i ∈ Set.Icc (0 : ℝ) 1)

include hp hq in
theorem mix_density (y : I → Bool) :
    (mix m q).weight y = (toss p).weight y * density m p q y := by
  unfold mix output density toss
  simp only [pi, ← expect_mul_left, ← Finset.prod_mul_distrib]
  exact expect_congr _ fun x => Finset.prod_congr rfl fun i _ => coin_ratio (hp i) (hq x i) _

omit [DecidableEq I] in
include hp hq in
theorem mix_nonneg (y : I → Bool) : 0 ≤ density m p q y := by
  apply expect_nonneg
  intro x
  apply Finset.prod_nonneg
  intro i _
  unfold coinRatio
  split
  · exact div_nonneg (hq x i).1 (hp i).1.le
  · exact div_nonneg (sub_nonneg.mpr (hq x i).2) (sub_nonneg.mpr (hp i).2.le)

theorem coin_cross {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (b c : ℝ) :
    (coin a).expect (fun y => coinRatio a b y * coinRatio a c y) =
      1 + (b-a)*(c-a)/(a*(1-a)) := by
  rw [coin_mean ⟨ha.1.le,ha.2.le⟩]
  simp only [coinRatio,Bool.false_eq_true,↓reduceIte]
  have h := ha.1.ne'
  have h' := (sub_pos.mpr ha.2).ne'
  field_simp
  ring

include hp in
theorem mix_second (q : X → I → ℝ) :
    (toss p).expect (fun y => (density m p q y)^2) =
      m.expect fun x => m.expect fun z =>
        ∏ i, (1 + (q x i-p i)*(q z i-p i)/(p i*(1-p i))) := by
  let r := fun (x : X) (y : I → Bool) => ∏ i, coinRatio (p i) (q x i) (y i)
  have he (y) : density m p q y ^ 2 =
      m.expect fun x => m.expect fun z => r x y * r z y := by
    simp only [expect_mul_left,expect_mul_right,sq,r,density]
  simp only [he]
  rw [swap_expect]
  apply expect_congr
  intro x
  rw [swap_expect]
  apply expect_congr
  intro z
  simp only [r,← Finset.prod_mul_distrib]
  rw [toss,expect_pi_product _ (fun i b => coinRatio (p i) (q x i) b * coinRatio (p i) (q z i) b)]
  exact Finset.prod_congr rfl fun i _ => coin_cross (hp i) _ _

include hp hq in
theorem mix_compare {B : ℝ} (hB : 0 < B)
    (hb : (toss p).expect (fun y => density m p q y ^ 2) ≤ B) :
    let q' := fun x i => (p i + q x i)/2
    Controls (toss p) (mix m q') B ∧ Controls (mix m q') (toss p) B := by
  let R := noise (fun i => coin (p i))
  have h0 (i) : p i ∈ Set.Icc (0 : ℝ) 1 := ⟨(hp i).1.le,(hp i).2.le⟩
  have hh : (mix m q).output R = mix m (fun x i => (p i + q x i)/2) := by
    unfold mix
    rw [output_assoc]
    congr 1
    funext x
    unfold toss R noise
    rw [pi_output (fun i => coin (q x i)) (fun i => refresh (coin (p i)))]
    simp only [coin_refresh (h0 _) (hq _ _)]
  have hz : (toss p).output R = toss p := by
    unfold toss R noise
    rw [pi_output (fun i => coin (p i)) (fun i => refresh (coin (p i)))]
    simp only [coin_refresh (h0 _) (h0 _),add_self_div_two]
  have hf := controls_output _ _ R (controls_of_ratio _ _ _ _ (mix_density m hp hq) hb)
  rw [hh,hz] at hf
  refine ⟨hf,?_⟩
  rw [← hh]
  exact reverse_controls _ _ _ hB (mix_nonneg m hp hq) (mix_density m hp hq) hb

end Visibility

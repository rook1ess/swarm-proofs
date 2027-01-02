module

public import Astra.Gram
public import Astra.Signal

@[expose] public section
noncomputable section
namespace Astra.Signal
open Function FiniteLaw

variable {X Y Z : Type*} [Fintype Y] [Fintype Z] (K : Signal X Y) (R : Signal X Z)

def ratio (x u : X) (y : Y) := K.lr u y / K.lr x y

def cross (x u v : X) := (K.send x).expect fun y => K.ratio x u y*K.ratio x v y

theorem expect_ratio (x u : X) (f : Y → ℝ) :
    (K.send x).expect (fun y => f y*K.ratio x u y) = (K.send u).expect f := by
  rw [send_expect,send_expect]
  apply expect_congr
  intro y
  unfold ratio
  have h := K.pos x y
  field_simp

theorem ratio_one (x u : X) : (K.send x).expect (K.ratio x u) = 1 := by
  simpa only [one_mul,expect_const] using K.expect_ratio x u (fun _ => 1)

theorem cross_center (x u v : X) :
    (K.send x).expect (fun y => (K.ratio x u y-1)*(K.ratio x v y-1)) = K.cross x u v-1 := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,expect_sub,ratio_one,expect_const,cross,
    sub_self,sub_zero]

theorem centered_shift (x u : X) (f : Y → ℝ) :
    (K.send x).expect (fun y => (f y - (K.send x).expect f)*(K.ratio x u y-1)) =
    (K.send u).expect f - (K.send x).expect f := by
  simp only [sub_mul,mul_sub,mul_one,expect_sub,expect_ratio,expect_const,sub_self,sub_zero]

theorem cross_both (x u v : X) :
    (K.both R).cross x u v = K.cross x u v*R.cross x u v := by
  have he (y : Y × Z) : (K.both R).ratio x u y*(K.both R).ratio x v y =
      (K.ratio x u y.1*K.ratio x v y.1)*(R.ratio x u y.2*R.ratio x v y.2) := by
    simp only [ratio,both,div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [cross,both_send,he,expect_bind,expect_mul_left,expect_mul_right]

variable {I L : Type*} [Fintype I] [DecidableEq I] (A : Signal (I → L) Y)

def RowBound (B : ℝ) := ∀ (x : I → L) (a : L) i,
    ∑ j, |A.cross x (update x i a) (update x j a)-1| ≤ B

theorem label_bound {B : ℝ} (hb : 0 ≤ B) (hr : A.RowBound B)
    (x : I → L) (a : L) (f : Y → ℝ) :
    ∑ i, ((A.send (update x i a)).expect f - (A.send x).expect f)^2 ≤
      B*(A.send x).covariance f f := by
  let r i y := A.ratio x (update x i a) y - 1
  have hh : ∀ i, ∑ j, |(A.send x).expect (fun y => r i y * r j y)| ≤ B := by
    simpa only [r,cross_center] using! hr x a
  have h := (A.send x).gram_bound r hh (fun y => f y-(A.send x).expect f) hb
  simp only [r,centered_shift] at h
  rw [covariance_centered]
  simpa only [sq] using! h

variable [Fintype L]

theorem output_variance {B : ℝ} (hb : 0 ≤ B) (hr : A.RowBound B)
    (q : FiniteLaw L) (f : Y → ℝ) :
    let p := pi (fun _ : I => q)
    (p.output A.send).covariance f f ≤ (1+B)*p.expect (fun x => (A.send x).covariance f f) := by
  intro p
  have ht : (p.output A.send).covariance f f =
      p.expect (fun x => (A.send x).covariance f f) +
      p.covariance (fun x => (A.send x).expect f) (fun x => (A.send x).expect f) := by
    simpa only [covariance,expect_bind,output_expect] using!
      p.variance_bind A.send (fun z => f z.2)
  rw [ht,add_mul,one_mul]
  apply add_le_add le_rfl
  apply (var_resample (fun _ : I => q) (fun x => (A.send x).expect f)).trans
  unfold resample
  rw [← expect_mul_left]
  simp_rw [← expect_fintype_sum]
  apply expect_mono
  intro x
  exact (q.expect_mono fun a => A.label_bound hb hr x a f).trans_eq (q.expect_const _)

end Astra.Signal

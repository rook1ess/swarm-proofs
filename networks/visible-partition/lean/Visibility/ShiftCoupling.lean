module
public import Visibility.BirthQuadratic
public import Visibility.Residual

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Star
variable {L : Type*} [Fintype L] {n k : ℕ} [NeZero n] {C : ℝ}
    (u : Fin (n+1) → Msg L) (v : Fin n → Msg L)

theorem distance_le_two (a b : Msg L) : distance₁ a b ≤ 2 := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => abs_sub (a.val i) (b.val i)).trans
  simp only [abs_of_nonneg (a.property.1 _),abs_of_nonneg (b.property.1 _),
    Finset.sum_add_distrib,a.property.2,b.property.2]
  norm_num

def moveDist :=
  2/((n:ℝ)+1) + (uniform (Fin n)).expect fun i => distance₁ (u i.succ) (v i)

theorem move_dist_pos : 0 ≤ moveDist u v :=
  add_nonneg (by positivity) (expect_nonneg _ fun _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem coupling_one (hc : 0 ≤ C) {f : Msg L → ℝ}
    (hl : ∀ a b, |f a-f b| ≤ C*distance₁ a b) :
    |(uniform (Fin (n+1))).expect (fun i => f (u i)) -
      (uniform (Fin n)).expect (fun i => f (v i))| ≤ C*moveDist u v := by
  let p := uniform (Fin n)
  let μ := p.expect (fun i => f (u i.succ))
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have he : (uniform (Fin (n+1))).expect (fun i => f (u i)) - μ = (f (u 0)-μ) / (n+1) := by
    unfold μ p
    simp only [expect_uniform,Fintype.card_fin,Nat.cast_succ]
    rw [Fin.sum_univ_succ]; field_simp; ring
  apply (abs_sub_le _ μ _).trans
  rw [moveDist,mul_add]
  apply add_le_add
  · rw [he,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold μ
    rw [← p.expect_const (f (u 0)),← expect_sub]
    exact p.abs_expect_le fun i => (hl _ _).trans
      (mul_le_mul_of_nonneg_left (distance_le_two _ _) hc)
  · unfold μ p
    rw [← expect_sub,← expect_mul_left]
    exact (abs_expect_sum _ _).trans (expect_mono _ fun i => hl _ _)

theorem coupling_draw (hc : 0 ≤ C) {f : Children L k → ℝ}
    (hl : ∀ a b, |f a-f b| ≤ C*∑ j, distance₁ (a j) (b j)) :
    |(positions (n+1) k).expect (fun z => f (fun j => u (z j))) -
      (positions n k).expect (fun z => f (fun j => v (z j)))| ≤
      k * (C*moveDist u v) := by
  induction k with
  | zero =>
    let e : Children L 0 := Fin.elim0
    have h (x : Children L 0) : f x = f e := congrArg f (Subsingleton.elim _ _)
    simp only [h,expect_const,sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    let g := fun (a : Children L k) (x : Msg L) => f (prepend x a)
    let h := fun (a : Children L k) => (uniform (Fin n)).expect fun i => g a (v i)
    have h₁ (a : Children L k) (x y : Msg L) : |g a x - g a y| ≤ C*distance₁ x y := by
      apply (hl _ _).trans_eq
      simp [Fin.sum_univ_succ,prepend,distance₁]
    have h₂ (a b : Children L k) : |h a-h b| ≤ C*∑ j, distance₁ (a j) (b j) := by
      unfold h
      rw [← expect_sub]
      apply abs_expect_le
      intro i
      apply (hl _ _).trans_eq
      simp [Fin.sum_univ_succ,prepend,distance₁]
    have split {r : ℕ} [NeZero r] (w : Fin r → Msg L) :
        (positions r (k+1)).expect (fun z => f (fun j => w (z j))) =
        (positions r k).expect (fun z => (uniform (Fin r)).expect fun i =>
          g (fun j => w (z j)) (w i)) := by
      rw [positions,expect_cons]
      apply expect_congr
      intro z
      apply expect_congr
      intro i
      apply congrArg f
      funext j; refine Fin.cases ?_ (fun d => ?_) j <;> simp [prepend]
    rw [split u,split v,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (C*moveDist u v))]
    apply (abs_sub_le _ ((positions (n+1) k).expect (fun z => h (fun j => u (z j)))) _).trans
    apply add_le_add _ (ih h₂)
    rw [← expect_sub]
    exact abs_expect_le _ fun z => coupling_one u v hc (h₁ _)

end Star
end Visibility

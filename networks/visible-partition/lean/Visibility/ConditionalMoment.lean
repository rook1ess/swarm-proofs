module
public import Visibility.PairKernel
public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real SmallCoupling

namespace SmallCoupling
theorem pair_sum {X : Type*} [Fintype X] {n : ℕ} {p : Fin n → FiniteLaw X}
    {F : Pair (Fin n) X} (h : Centered p F) (x : Labels n X) :
    (∑ e : Edge n, 2*F e.val.1 e.val.2 (x e.val.1) (x e.val.2)) =
    total Finset.univ F x := by
  have he := edge_sum (fun i j => F i j (x i) (x j)) (fun _ _ => h.swap _ _ _ _)
  rw [total,he,← Finset.mul_sum]
  simp only [h.diag,Finset.sum_const_zero,add_zero]

theorem cross_exact {n t b : ℝ} (hn : 0 < n) (ht : 0 < t) (hb : 0 < b)
    (hu : 2*t*b ≤ n) (x y : ℝ) :
    ((t*x/n-t*b/n)*(t*y/n-t*b/n))/(t*b/n*(1-t*b/n)) =
    2*(t/(2*b*(n-t*b))*((x-b)*(y-b))) := by
  have h : 0 < n-t*b := by linarith
  rw [show 1-t*b/n=(n-t*b)/n by field_simp]
  field_simp

end SmallCoupling

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {n : ℕ} {t : ℝ}

def refinedRates (t : ℝ) (c : Labels n C) (x : Labels n L) :=
  M.rate t (projectLabels π c x)

theorem interaction_eq (ht : 0 < t) (c : Labels n C) (hn : 0 < (n:ℝ))
    (hu : ∀ i j, 2*t*(M.quotient π).kernel i j ≤ n)
    (x y : Labels n L) (e : Edge n) :
    let p := (M.quotient π).rate t c e
    let q := M.refinedRates π t c
    ((q x e-p)*(q y e-p))/(p*(1-p)) =
      2*M.pairedInteraction π t c e.val.1 e.val.2
        (x e.val.1,y e.val.1) (x e.val.2,y e.val.2) := by
  dsimp only
  rw [pairedInteraction,ite_eq_right e.property.ne]
  exact cross_exact hn ht ((M.quotient π).positive _ _) (hu _ _) _ _

theorem conditional_second (he : M.Equitable π) (ht : 0 < t) (h : M.WeakResidual π t)
    (c : Labels n C) (hn : 0 < (n:ℝ)) (hu : ∀ i j, 2*t*(M.quotient π).kernel i j ≤ n)
    (hp : ∀ e, (M.quotient π).rate t c e ∈ Set.Ioo (0:ℝ) 1) :
    let p := (M.quotient π).rate t c
    (toss p).expect (fun g => density (M.disintegrated π c) p (M.refinedRates π t c) g ^ 2) ≤
      exp (1/8) := by
  intro p
  let K := M.pairedInteraction π t c
  have hk := M.centered_interaction π he t c
  have hf := M.interaction_small π ht h c hn hu
  have hcard : (Fintype.card (Fin n):ℝ)*(1/(8*(n:ℝ))) ≤ 1/8 := by
    rw [Fintype.card_fin]; exact le_of_eq (by field_simp)
  have hh := small_pair hk (by positivity) hf hcard
  rw [mix_second _ hp]
  unfold refinements at hh
  rw [expect_paired (fun i => M.within π (c i)) (fun i _ => M.within π (c i))] at hh
  apply le_trans _ hh
  apply expect_mono
  intro x
  apply expect_mono
  intro y
  let z := fun i => (x i,y i)
  let T := fun e : Edge n => 2*K e.val.1 e.val.2 (z e.val.1) (z e.val.2)
  have hz (e) : 0 ≤ 1+T e := by
    have hl : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (by
      intro he; subst n; simp at hn)
    have hb : 1/(8*(n:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    unfold T K
    linarith [(abs_le.mp (hf e.val.1 e.val.2 (z e.val.1) (z e.val.2))).1]
  simp_rw [M.interaction_eq π ht c hn hu]
  change (∏ e, (1+T e)) ≤ exp (total Finset.univ K z)
  rw [← pair_sum hk,exp_sum]
  exact Finset.prod_le_prod₀ (fun e _ => hz e) (fun e _ => by
    rw [add_comm]; exact add_one_le_exp (T e))

end SBM
end Visibility

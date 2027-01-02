module

public import Astra.HitMoment

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary Supply

theorem three_errors {x y z w u v : ℝ} (hy : |y-z| ≤ u) (hz : |w-z| ≤ v) :
    (x-w)^2 ≤ 3*((x-y)^2+u^2+v^2) := by
  have he := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have hf := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  nlinarith only [he,hf,sq_nonneg ((x-y)-(y-z)),sq_nonneg ((x-y)+(w-z)),
    sq_nonneg ((y-z)+(w-z))]

namespace Sym
variable {L Y : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype Y] (S : Sym L)
    {n : ℕ} [NeZero n] {M t : ℝ} (B : Signal (Labels n L) Y)
    (s : Small (t/n) S.upper) {P : RootPlan L} {A : Supply L}
    (h : Fits M t A) (hP : P.Valid S n A) (hu : ∀ i : Fin n, Nonempty (PartitionAt S i B P))

def finiteCharge (B : Signal (Labels n L) Y) (s : Small (t/n) S.upper) (M b : ℝ) :=
  3*(S.cavityCharge B s b + 9*S.hitCost t/n + S.slotCharge M t b^2/n)

theorem charge_nonneg (b : ℝ) : 0 ≤ S.finiteCharge B s M b := by
  have := S.cavityLip_pos s
  have := S.hr.1
  unfold finiteCharge cavityCharge starFactor hitCost
  positivity

include hu hP in
theorem sample_residual {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    (S.model.iid n).after (S.data B s).send (fun p =>
      (S.readError M (raw h) (empirical p) f)^2) ≤
        S.finiteCharge B s M A.mass * ((k+1:ℕ):ℝ)^2 := by
  let K := (S.data B s).send
  let P₀ := S.model.iid n
  let r := (k:ℝ)+1
  let w := S.slotCharge M t A.mass
  have he (p : FiniteLaw (Labels n L)) :
      S.readError M (raw h) (empirical p) f ^ 2 ≤
      3*(S.cavityTest P t f p^2+(3*r*S.hitFee t p)^2+(w/n)^2) :=
    three_errors (S.proxy_to_hits s p P hf)
      (S.slot_network hP p h s ⟨f,hf.cont⟩ hf.bound)
  apply (P₀.after_mono K he).trans
  simp only [mul_pow (3*r),after_mul,after_add,after_const]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr : 1 ≤ r := by unfold r; simp
  have hz : (w/n)^2 ≤ w^2/n*r^2 := by
    rw [div_pow]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith : 0 < (n:ℝ))
      (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hx := S.cavity_residual s hP hu hf
  have hh := le_trans (after_nonneg _ _ (fun _ => sq_nonneg _)) hx
  have ht : r*S.cavityCharge B s A.mass ≤ S.cavityCharge B s A.mass*r^2 := by
    apply (le_mul_of_one_le_right hh hr).trans_eq
    unfold r; ring
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hx.trans ht)
    (mul_le_mul_of_nonneg_left (S.hit_second K t) (sq_nonneg _))) hz)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  rw [Nat.cast_succ]
  unfold finiteCharge w r
  ring

include hu hP in
theorem full_residual :
    S.errorMoment (S.data B s) M (raw h) ≤
    sampleConstant (Fintype.card L) 2 S.residualRate*S.finiteCharge B s M A.mass :=
  S.error_moment_bound _ _ h.pos.le 2 (S.charge_nonneg B s _) (fun _ _ =>
    S.sample_residual B s h hP hu)

end Sym
end Astra

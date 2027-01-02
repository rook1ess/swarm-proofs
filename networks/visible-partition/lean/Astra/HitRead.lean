module

public import Astra.HitState

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

theorem FiniteLaw.after_combine {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : FiniteLaw X) (K : X → FiniteLaw Y) (R : X → FiniteLaw Z) (F : FiniteLaw X → ℝ) :
    p.after (fun x => (K x).bind (fun _ => R x)) F =
      p.after K (fun r => r.after R F) := by
  let H := fun x => (K x).bind (fun _ => R x)
  have he (y : Y) (z : Z) (x : X) :
      (p.output H).weight (y,z)*(p.posterior H (y,z)).weight x =
      ((p.output K).weight y * ((p.posterior K y).output R).weight z) *
        ((p.posterior K y).posterior R z).weight x := by
    rw [bayes,bayes_twice,mul_assoc]
    rfl
  unfold after expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => he y z x)
  rw [← Finset.mul_sum,← Finset.mul_sum,total,total,mul_one,mul_one] at hh
  rw [← mul_assoc]
  change (p.output H).weight (y,z) * F (p.posterior H (y,z)) = _
  by_cases hv : (p.output H).weight (y,z) = 0
  · rw [← hh,hv,zero_mul,zero_mul]
  · have hm := he y z
    simp only [← hh] at hm
    rw [← hh,ext_weight (fun x => mul_left_cancel₀ hv (hm x))]

namespace Sym
variable {L : Type} [Fintype L] [Nonempty L] (S : Sym L) {n : ℕ} (v : Children L n)
    (q : FiniteLaw L) {a : ℝ} {k : ℕ} {f : Msg L → ℝ}
    (s : Small a S.upper) (hf : SampleTest k f)

def hitChannel (v : Children L n) (a : ℝ) (b : L) := trial (fun i => S.row b (v i)) a

include s hf in
theorem hit_error :
    |q.readPay (S.hitChannel v a) f - S.hitTest v a f q.message| ≤
      3*((k:ℝ)+1)*q.expect (fun b => Real.exp (n*(2*(a*S.upper))) *
        (|∑ i, a*(S.row b (v i)-1)| + n*(4*(a*S.upper)^2))) := by
  let K := S.hitChannel v a
  let R := trial (fun _ : Fin n => 1) a
  have he g := hf.weighted_lip (q.posterior K g).message (S.hitState q.message v g)
    ((q.output K).nonneg g) (mul_nonneg (R.nonneg g) (S.hitScale_pos v q.message g).le)
  simp only [mul_assoc (R.weight _) (S.hitScale _ _ _),hitState_weight,message,bayes] at he
  have ht (b : L) (g : Obs (Fin n)) :
      q.weight b * (K b).weight g-R.weight g*(q.weight b*hits (fun i => S.row b (v i)) g) =
      q.weight b*((K b).weight g-R.weight g*hits (fun i => S.row b (v i)) g) := by ring
  simp only [ht,abs_mul,abs_of_nonneg (q.nonneg _)] at he
  unfold readPay after hitTest expect
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun g _ => he g).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hits_variation s
    (fun i => ⟨S.row_pos b (v i),S.row_upper b (v i)⟩)) (q.nonneg b)

end Sym
end Astra

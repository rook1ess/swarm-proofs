module

public import Astra.RoundMass
public import Astra.DirectionNet

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}
open MeasureTheory

def modulus (S : Sym L) := S.width*(S.r*qreal L)

omit [DecidableEq L] in
theorem modulus_pos (S : Sym L) : 0 < modulus S :=
  mul_pos S.width_pos (mul_pos S.hr.1 (qpos L))

omit [DecidableEq L] in
theorem link_bound (S : Sym L) (x y : Msg L) : |Real.log (S.link x y)| ≤ S.width :=
  S.log_bound ⟨(half_le_self S.lower_pos.le).trans (S.link_lower x y),
    (S.link_upper x y).trans (by linarith [S.upper_ge])⟩

omit [DecidableEq L] in
theorem price_lip (S : Sym L) {x y : Msg L} (h : ∀ a, |x.val a-y.val a| ≤ ε) (z : Msg L) :
    |Λ (S.link x z)-Λ (S.link y z)| ≤ modulus S * ε := by
  have he : |∑ a, (x.val a-y.val a)*z.val a| ≤ ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hh (a : L) : |(x.val a-y.val a)*z.val a| ≤ ε*z.val a := by
      rw [abs_mul,abs_of_nonneg (z.property.1 a)]
      exact mul_le_mul_of_nonneg_right (h a) (z.property.1 a)
    exact (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hh a)).trans_eq
      (by rw [← Finset.mul_sum,z.property.2,mul_one])
  have hl : S.link x z - S.link y z = S.r*qreal L*∑ a, (x.val a-y.val a)*z.val a := by
    simp only [Sym.link,sub_mul,Finset.sum_sub_distrib]
    ring
  apply (Λ_lip (S.link_pos x z) (S.link_pos y z) (link_bound S x z) (link_bound S y z)).trans
  rw [hl,abs_mul,abs_of_pos (mul_pos S.hr.1 (qpos L)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (modulus_pos S).le

omit [DecidableEq L] in
theorem probe_lip (S : Sym L) {x y : Msg L} (h : ∀ a, |x.val a-y.val a| ≤ ε) (ν : Law L) :
    |S.probe ν x-S.probe ν y| ≤ modulus S*ε := by
  unfold Sym.probe
  rw [← integral_sub (compact_int (S.log_link_cont _)) (compact_int (S.log_link_cont _))]
  exact evalLaw_abs ν (fun z => price_lip S h z)

variable {M H : ℕ} [NeZero M] [NeZero H]

theorem bins_probe (S : Sym L) (M : ℕ) [NeZero M] (μ ν : Law L) :
    |S.coupling μ ν-(bins M μ).expect (fun b => S.probe ν (decode b))| ≤
      modulus S*((1+qreal L)/M) := by
  obtain ⟨hi,he⟩ := bin_integral M μ (fun b => S.probe ν (decode b))
  change |(∫ x, S.probe ν x ∂μ.toMeasure)-_| ≤ _
  rw [← he,← integral_sub (compact_int (S.probe_cont _)) hi]
  exact evalLaw_abs μ (fun x => probe_lip S (decode_near M x) ν)

end Astra.Scheme

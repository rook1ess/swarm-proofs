module

public import Astra.SeriesDetection

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw Filter Topology

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
  {w : L → ℝ} (hw : ∀ i, |w i| ≤ 1) (hz : ∑ i, w i = 0)

include hw hz in
theorem pair_direction {t : ℝ} (ht : 0 < t) (hs : t ≤ S.r) :
    ∃ D : Direction L Bool, ∀ u, S.probe D.law u = pairProbe t (linearTest w u) := by
  let q := qreal L
  let a (b : Bool) := if b then t else -t/2
  have hq : 0 < q := qpos L
  have hr := S.hr.1
  let V (b : Bool) : Msg L :=
    ⟨fun i => (1-a b/S.r*w i)/q, by
      intro i
      have ha : |a b| ≤ S.r := by
        unfold a; split
        · rwa [abs_of_pos ht]
        · rw [abs_div,abs_neg,abs_of_pos ht]; norm_num; linarith
      refine div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans ?_)) hq.le
      rw [abs_mul,abs_div,abs_of_pos hr]
      exact (mul_le_of_le_one_right (by positivity) (hw i)).trans ((div_le_one hr).mpr ha),
     by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact div_self hq.ne'⟩
  have hb : Centered ((coin (1/3)).atoms V) := by
    intro i
    rw [atoms_int,coin_mean (by constructor <;> norm_num)]
    change 1/3*((1-t/S.r*w i)/q)+(1-1/3)*((1-(-t/2)/S.r*w i)/q) = q⁻¹
    ring
  have he (b : Bool) (u : Msg L) : S.link u (V b) = 1-a b*linearTest w u := by
    have hv i : S.row i (V b) = 1-a b*w i := by
      change 1+S.r*(q*((1-a b/S.r*w i)/q)-1) = _
      field_simp; ring
    rw [link_rows,linearTest,Finset.mul_sum]
    simp only [hv,mul_sub,mul_one,Finset.sum_sub_distrib,u.property.2]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨⟨coin (1/3),V,hb⟩,fun u => ?_⟩
  rw [probe,Direction.law,atoms_int,coin_mean (by constructor <;> norm_num),he,he]
  change 1/3*Λ (1-t*_) + (1-1/3)*Λ (1-(-t/2)*_) = _
  rw [show (1:ℝ)-1/3=2/3 by norm_num]; rfl

variable {ι : Type*} {l : Filter ι} {D : ι → Evaluator L}

def Blind (l : Filter ι) (D : ι → Evaluator L) :=
  ∀ R : Direction L Bool, Dies l (fun i => D i (S.probe R.law))

include hw hz in
theorem blind_power (hd : ∀ i, Limited (D i)) (hb : ∀ i, SampleBound (D i) 1 S.testBase)
    (hp : S.Blind l D) (k : ℕ) :
    Dies l (fun i => D i (fun u => linearTest w u^(k+2))) := by
  let f := linearTest w
  let A n i := contrast n*D i (fun u => f u^(n+2))
  have ha (n i) : |A n i| ≤ 1*S.testBase^(n+2) := by
    unfold A
    rw [abs_mul,abs_of_pos (contrast_range n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (contrast_range n).2).trans
      (hb i _ _ (SampleTest.power hw _))
  apply Dies.strip (contrast_range k).1.ne'
  apply series_detect (one_pos.trans S.base_gt) one_pos A ha _ k
  intro ε hε
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hε S.hr.1)
  obtain ⟨R,hR⟩ := S.pair_direction hw hz ht (lt_min_iff.mp h).2.le
  refine ⟨t,ht,(lt_min_iff.mp h).1,_,hp R,fun i => ?_⟩
  have ht' : |t| < 1 := by rw [abs_of_pos ht]; exact (lt_min_iff.mp h).2.trans S.hr.2
  have hu (u : Msg L) : |linearTest w u| ≤ 1 := by
    simpa only [expect,Msg.dist,linearTest,mul_comm] using! (u.dist.abs_expect_le hw)
  rw [funext hR]
  convert (hd i).pair_series (linear_cont w) hu ht' using 1
  funext j
  unfold A f; ring

end Astra.Sym

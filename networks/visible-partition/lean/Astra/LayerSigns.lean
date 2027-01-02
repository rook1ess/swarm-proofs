module

public import Astra.FadedLink

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {D : Evaluator L} {μ ν : Law L}

def layerRead (j : ℕ) (D : Evaluator L) :=
  D (fun u => D (fun v => Λ (1-(-S.fadedTime j)*tensor coord u v)))

theorem layerRead_eq (j : ℕ) (hμ : Centered μ) (hν : Centered ν) :
    S.fadedPair j (gapEval μ ν) = S.fadedScale j * S.layerRead j (gapEval μ ν) := by
  have h : NullAffine (gapEval μ ν) :=
    ⟨gap_const _ _,fun a => sub_eq_zero.mpr ((hμ a).trans (hν a).symm)⟩
  have hx : Continuous (Function.uncurry (fun u v : Msg L => 1-(-S.fadedTime j)*tensor coord u v)) :=
    continuous_const.sub (continuous_const.mul (tensor_cont coord_sample))
  have hp (u v : Msg L) : 0 < 1-(-S.fadedTime j)*tensor coord u v :=
    pos_of_mul_pos_right ((S.link_pos _ _).trans_eq (S.link_layers u v j)) (S.fadedScale_pos j).le
  have hc : Continuous (Function.uncurry (fun u v : Msg L => Λ (1-(-S.fadedTime j)*tensor coord u v))) :=
    ((hx.mul (hx.log fun z => (hp z.1 z.2).ne')).sub hx).add continuous_const
  unfold fadedPair layerRead
  simp_rw [S.faded_inner h (linear_gap _ _) j]
  exact (linear_gap μ ν).scale (gap_cont _ _ hc) _

def wordCoef (D : Evaluator L) (k : ℕ) := logCoef k*(-1:ℝ)^(k+2)*wordEnergy D (k+2)

theorem layer_series (hd : Limited D) (j : ℕ) (hj : S.fadedTime j < 1) :
    HasSum (fun k : ℕ => wordCoef D k * (S.fadedTime j)^(k+2)) (S.layerRead j D) := by
  have ht : |-S.fadedTime j| < 1 := by rwa [abs_neg,abs_of_pos (S.fadedTime_pos _)]
  have hs := tensor_series coord_sample hd hd ht
  convert hs using 1 <;> try rfl
  funext k
  rw [word_quadratic hd.1,wordCoef,neg_eq_neg_one_mul (S.fadedTime j),mul_pow]
  ring

theorem coef_bound (hd : Limited D) (hb : SampleBound D 1 S.testBase) (k : ℕ) :
    |wordCoef D k| ≤ 1*(S.testBase^2)^(k+2) := by
  have he := tensor_bound coord_sample hd.1 hd.1 hb hb (one_pos.trans S.base_gt).le (k+2)
  rw [word_quadratic hd.1,one_mul] at he
  rw [wordCoef,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_pos (logCoef_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (logCoef_range _).2).trans he

theorem signed_moments {ι : Type} {l : Filter ι} (E : ι → Evaluator L)
    (hd : ∀ i, Limited (E i)) (hb : ∀ i, SampleBound (E i) 1 S.testBase)
    (hv : ∀ j, Dies l (fun i => S.layerRead j (E i))) (k : ℕ) :
    Dies l (fun i => wordEnergy (E i) (k+2)) := by
  let b := S.testBase^2
  have hp := one_pos.trans S.base_gt
  have hq : 0 < b := by unfold b; positivity
  have hs (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ v : ι → ℝ, Dies l v ∧
      ∀ i, HasSum (fun n => wordCoef (E i) n*t^(n+2)) (v i) := by
    obtain ⟨j,hj⟩ := (S.fadedTime_lim.eventually (gt_mem_nhds
      (show 0 < min ε 1 by positivity))).exists
    rw [lt_min_iff] at hj
    exact ⟨_,S.fadedTime_pos j,hj.1,_,hv j,fun i => S.layer_series (hd i) j hj.2⟩
  have hh := series_detect hq one_pos (fun k i => wordCoef (E i) k)
    (fun n i => S.coef_bound (hd i) (hb i) n) hs k
  exact Dies.strip (mul_ne_zero (logCoef_range k).1.ne' (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))) hh

end Astra.Sym

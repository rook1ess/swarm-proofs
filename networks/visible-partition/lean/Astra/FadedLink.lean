module

public import Astra.WordEnergy

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology
variable {L : Type} [Fintype L] {D : Evaluator L}

structure NullAffine (D : Evaluator L) : Prop where
  const : ∀ c : ℝ, D (fun _ => c) = 0
  first : ∀ a, D (coord a) = 0

theorem NullAffine.tensor_zero (h : NullAffine D) (hd : LinearEval D) (u : Msg L) :
    D (tensor coord u) = 0 := by
  change D (fun v => ∑ a, u.val a*coord a v) = _
  rw [hd.sum _ (fun a v => u.val a*coord a v) (fun a => continuous_const.mul (coord_cont a))]
  exact Finset.sum_eq_zero fun a _ => by rw [hd.scale (coord_sample a).cont,h.first,mul_zero]

namespace Sym
variable [Nontrivial L] (S : Sym L)

def fadedRate (j : ℕ) := S.r^(j+1)
def fadedScale (j : ℕ) := 1-S.fadedRate j
def fadedTime (j : ℕ) := S.fadedRate j*qreal L/S.fadedScale j

omit [Nontrivial L] in
theorem fadedScale_pos (j : ℕ) : 0 < S.fadedScale j :=
  sub_pos.mpr (pow_lt_one₀ S.hr.1.le S.hr.2 (by omega))

theorem fadedTime_pos (j : ℕ) : 0 < S.fadedTime j :=
  div_pos (mul_pos (pow_pos S.hr.1 _) (qpos L)) (S.fadedScale_pos j)

omit [Nontrivial L] in
theorem fadedTime_lim : Tendsto S.fadedTime atTop (𝓝 0) := by
  have hr : Tendsto S.fadedRate atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one S.hr.1.le S.hr.2).comp (tendsto_add_atTop_nat 1)
  simpa only [zero_mul,sub_zero,zero_div] using!
    (hr.mul_const (qreal L)).div (hr.const_sub 1) (by norm_num)

theorem fade_tensor (u v : Msg L) :
    tensor coord (S.fade u) v = (1-S.r)*(qreal L)⁻¹+S.r*tensor coord u v := by
  simp only [tensor,FiniteLaw.expect,Msg.dist,coord,fade_val,add_mul,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,v.property.2,mul_one]

theorem link_layers (u v : Msg L) (j : ℕ) :
    S.link (S.layers j u) v = S.fadedScale j * (1-(-S.fadedTime j)*tensor coord u v) := by
  have he (j : ℕ) (x : Msg L) :
      S.link (S.layers j x) v = 1-S.fadedRate j+S.fadedRate j*qreal L*tensor coord x v := by
    induction j generalizing x with
    | zero => simp only [layers,id_eq,link,fadedRate,tensor,FiniteLaw.expect,Msg.dist,coord];ring
    | succ j ih =>
      rw [layers,ih,fade_tensor,show S.fadedRate (j+1) = S.fadedRate j*S.r by
        rw [fadedRate,fadedRate,pow_succ S.r (j+1)]]
      have := qpos L
      field_simp
      ring
  rw [he,neg_mul,sub_neg_eq_add,fadedTime,mul_add,mul_one,← mul_assoc,
    mul_div_cancel₀ _ (S.fadedScale_pos j).ne']
  rfl

def fadedPair (j : ℕ) (D : Evaluator L) :=
  D (fun u => D (fun v => Λ (S.link (S.layers j u) v)))

theorem faded_inner (h : NullAffine D) (hd : LinearEval D) (j : ℕ) (u : Msg L) :
    D (fun v => Λ (S.link (S.layers j u) v)) =
      S.fadedScale j*D (fun v => Λ (1-(-S.fadedTime j)*tensor coord u v)) := by
  let a := S.fadedScale j
  let t := -S.fadedTime j
  have hp := S.fadedScale_pos j
  have ht (v : Msg L) : 0 < 1-t*tensor coord u v :=
    pos_of_mul_pos_right ((S.link_pos _ _).trans_eq (S.link_layers u v j)) hp.le
  have hc : Continuous (fun v => 1-t*tensor coord u v) :=
    continuous_const.sub (continuous_const.mul (tensor_one coord_sample u).cont)
  have hg : Continuous (fun v => Λ (1-t*tensor coord u v)) :=
    ((hc.mul (hc.log fun v => (ht v).ne')).sub hc).add continuous_const
  have he v : Λ (S.link (S.layers j u) v) = Λ a+
      (a*Λ (1-t*tensor coord u v) + (-(a*Real.log a)*t)*tensor coord u v) := by
    rw [S.link_layers,Λ_mul hp (ht _)]
    unfold a t
    ring
  simp_rw [he]
  have hi : Continuous (fun v => a*Λ (1-t*tensor coord u v) + (-(a*Real.log a)*t)*tensor coord u v) :=
    (continuous_const.mul hg).add (continuous_const.mul (tensor_one coord_sample u).cont)
  rw [hd.plus continuous_const hi,h.const,zero_add,
    hd _ _ hg (tensor_one coord_sample u).cont,h.tensor_zero hd,mul_zero,add_zero]

end Sym
end Astra

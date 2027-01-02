module

public import Astra.Enriched

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw MeasureTheory
variable {L : Type*} [Fintype L] [Nontrivial L] {c : ℝ}

structure Tiny (L : Type*) [Fintype L] (c : ℝ) : Prop where
  pos : 0 < c
  half : c ≤ 1/2
  cap : c ≤ (qreal L)⁻¹

namespace Tiny
variable (hc : Tiny L c)

omit [Nontrivial L] in
include hc in
theorem room : 0 < 1-c := by linarith [hc.half]

def other (u : Msg L) : Msg L :=
  ⟨fun a => ((qreal L)⁻¹ - c*u.val a)/(1-c),by
    intro a
    have hu := (Finset.single_le_sum (f := u.val) (fun i _ => u.property.1 i)
      (Finset.mem_univ a)).trans_eq u.property.2
    exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right hc.pos.le hu).trans hc.cap))
      hc.room.le,by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum,u.property.2,mul_one]
    change (qreal L * (qreal L)⁻¹ - c)/(1-c) = _
    rw [mul_inv_cancel₀ (qpos L).ne', div_self hc.room.ne']⟩

theorem blend (u : Msg L) (a : L) :
    c*u.val a + (1-c)*(hc.other u).val a = (qreal L)⁻¹ := by
  simp only [other,mul_div_cancel₀ _ hc.room.ne']; ring

def point (u : Msg L) : Direction L Bool where
  base := coin c
  msg b := if b then u else hc.other u
  balanced := by
    intro a
    rw [atoms_int,coin_mean ⟨hc.pos.le,by linarith [hc.half]⟩]
    exact hc.blend u a

end Tiny

namespace Sym
variable (S : Sym L) (hc : Tiny L c)

theorem other_link (u v : Msg L) :
    c*S.link u v + (1-c)*S.link (hc.other u) v = 1 := by
  rw [link_rows,link_rows,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  have he (a : L) : c*(u.val a * S.row a v) + (1-c)*((hc.other u).val a * S.row a v) =
      (origin L).val a * S.row a v := by
    rw [← mul_assoc,← mul_assoc,← add_mul,hc.blend]; rfl
  simp only [he,← S.link_rows]
  rw [S.link_comm,S.link_origin]

theorem other_small (u v : Msg L) :
    Λ (S.link (hc.other u) v) ≤ (2*c*S.upper)^2 := by
  have hb : |S.link u v - 1| ≤ S.upper := abs_le.mpr
    ⟨by linarith [S.link_pos u v,S.upper_ge],by linarith [S.link_upper u v]⟩
  refine (Λ_upper (S.link_pos _ _)).trans (sq_le_sq.mpr
    (le_trans ?_ (le_abs_self _)))
  apply le_of_mul_le_mul_left _ hc.room
  have he : (1-c)*(S.link (hc.other u) v-1) = -c*(S.link u v-1) := by
    linarith [S.other_link hc u v]
  rw [← abs_of_pos hc.room,← abs_mul,he,abs_mul,abs_neg,abs_of_pos hc.pos,abs_of_pos hc.room]
  exact (mul_le_mul_of_nonneg_left hb hc.pos.le).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hc.half (mul_nonneg hc.pos.le (zero_le_one.trans S.upper_ge))])

theorem other_bound (u : Msg L) (μ : Law L) :
    S.probe μ (hc.other u) ≤ (2*c*S.upper)^2 := by
  let v := hc.other u
  have h := S.link_cont_right v
  have he : Continuous (fun z => Λ (S.link v z)) :=
    ((h.mul (h.log fun z => (S.link_pos _ _).ne')).sub h).add continuous_const
  refine (integral_mono (μ := μ.toMeasure) (compact_int he) (integrable_const _)
    (S.other_small hc u)).trans_eq ?_
  simp

theorem point_test (μ : Law L) (u : Msg L) :
    S.coupling μ (hc.point u).law =
      c*S.probe μ u + (1-c)*S.probe μ (hc.other u) := by
  rw [coupling_comm]
  change (∫ v, S.probe μ v ∂(hc.point u).law.toMeasure) = _
  rw [Direction.law,atoms_int]
  exact coin_mean ⟨hc.pos.le,by linarith [hc.half]⟩ _

theorem point_error (μ ν : Law L) (u : Msg L) :
    c*|S.probe μ u - S.probe ν u| ≤
      |S.coupling μ (hc.point u).law - S.coupling ν (hc.point u).law| +
      (2*c*S.upper)^2 := by
  rw [point_test,point_test,show c*|S.probe μ u - S.probe ν u| = |c*(S.probe μ u - S.probe ν u)| by rw [abs_mul,abs_of_pos hc.pos]]
  have he (ξ : Law L) : (1-c)*S.probe ξ (hc.other u) ∈ Set.Icc 0 ((2*c*S.upper)^2) :=
    ⟨mul_nonneg hc.room.le (S.probe_nonneg _ _),
      (mul_le_of_le_one_left (S.probe_nonneg _ _) (by linarith [hc.pos])).trans
        (S.other_bound hc u ξ)⟩
  have h := le_abs_self (c*S.probe μ u + (1-c)*S.probe μ (hc.other u) -
      (c*S.probe ν u + (1-c)*S.probe ν (hc.other u)))
  have h' := neg_le_abs (c*S.probe μ u + (1-c)*S.probe μ (hc.other u) -
      (c*S.probe ν u + (1-c)*S.probe ν (hc.other u)))
  exact abs_le.mpr ⟨by linarith [(he μ).1,(he ν).2,(he μ).2,(he ν).1],
    by linarith [(he μ).1,(he ν).2]⟩

end Sym
end Astra

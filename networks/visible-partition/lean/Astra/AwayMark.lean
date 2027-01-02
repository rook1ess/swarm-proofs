module

public import Astra.EmptyStar

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function Signal

variable {L Y : Type} [Fintype L] [Nonempty L] [Fintype Y] {n : ℕ} [NeZero n]

def offSite (i : Fin n) (hn : 2 ≤ n) : FiniteLaw (Fin n) where
  weight j := if j=i then 0 else ((n:ℝ)-1)⁻¹
  nonneg j := by
    have hh : (1:ℝ) < n := by exact_mod_cast hn
    split; exact le_rfl; exact (inv_pos.mpr (sub_pos.mpr hh)).le
  total := by
    have hh : (1:ℝ) < n := by exact_mod_cast hn
    have he (j : Fin n) : (if j=i then 0 else ((n:ℝ)-1)⁻¹) =
        ((n:ℝ)-1)⁻¹ - (if j=i then ((n:ℝ)-1)⁻¹ else 0) := by split <;> ring
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    have := sub_pos.mpr hh
    field_simp

theorem site_split (i : Fin n) (hn : 2 ≤ n) (f : Fin n → ℝ) :
    (uniform (Fin n)).expect f =
      1/n*f i+(1-1/n)*(offSite i hn).expect f := by
  have hh : (1:ℝ) < n := by exact_mod_cast hn
  have hp := sub_pos.mpr hh
  have hm : 0 < (n:ℝ) := by positivity
  let g j := (if j=i then 1/(n:ℝ) else 0)*f j
  have he j : (uniform (Fin n)).weight j*f j =
      g j + (1-1/n)*(offSite i hn).weight j*f j := by
    simp only [g,uniform,Fintype.card_fin,offSite]
    split <;> field_simp <;> ring
  have hg : ∑ j, g j = 1/n*f i := by simp [g,ite_mul]
  simp only [expect,he,Finset.sum_add_distrib,hg,mul_assoc,← Finset.mul_sum]

def Signal.neutral (q : FiniteLaw Y) (X : Type) : Signal X Y where
  base := q
  lr _ _ := 1
  pos _ _ := one_pos
  avg _ := q.expect_const _

theorem Signal.after_neutral {X : Type} [Fintype X] (q : FiniteLaw Y)
    (p : FiniteLaw X) (F : FiniteLaw X → ℝ) :
    p.after (Signal.neutral q X).send F = F p := by
  have he y : (Signal.neutral q X).revise p y = p := by
    apply ext_weight; intro x
    simp [Signal.neutral,revise,mix]
  rw [← revise_after]
  simp only [he,expect_const]

namespace Direction
variable (D : Direction L Y) (S : Sym L)

def vertexRead : Signal L Y where
  base := D.base
  lr a y := S.row a (D.msg y)
  pos _ _ := S.row_pos _ _
  avg a := by
    rw [← atoms_int D.base D.msg (S.row a)]
    exact S.row_mean D.balanced _

def localMark (v : FiniteLaw (Fin n)) : Signal (Labels n L) (Fin n × Y) where
  base := v.bind fun _ => D.base
  lr x z := S.row (x z.1) (D.msg z.2)
  pos _ _ := S.row_pos _ _
  avg x := by
    rw [expect_bind]
    exact (v.expect_congr fun i => (D.vertexRead S).avg (x i)).trans (v.expect_const _)

def awayMark (i : Fin n) (hn : 2 ≤ n) := D.localMark S (offSite i hn)

omit [NeZero n] in
theorem local_after (p : FiniteLaw (Labels n L)) (v : FiniteLaw (Fin n))
    (F : FiniteLaw (Labels n L) → ℝ) :
    p.after (D.localMark S v).send F =
    v.expect (fun i => p.after ((D.vertexRead S).atSite i).send F) := by
  have he : (D.localMark S v).send =
      tagged v (fun i => ((D.vertexRead S).atSite i).send) := by
    funext x; apply ext_weight; intro y
    simp only [send,localMark,tagged,vertexRead,Signal.atSite,FiniteLaw.bind,mul_assoc]
  rw [he,tagged_after]

theorem split_mark (i : Fin n) (hn : 2 ≤ n) (p : FiniteLaw (Labels n L))
    (F : FiniteLaw (Labels n L) → ℝ) :
    p.after (D.mark S n).send F = 1/n*p.after ((D.vertexRead S).atSite i).send F+
      (1-1/n)*p.after (D.awayMark S i hn).send F := by
  change p.after (D.localMark S (uniform (Fin n))).send F = _
  rw [local_after,site_split i hn,awayMark,local_after]

omit [NeZero n] in
theorem away_ignores (i : Fin n) (hn : 2 ≤ n) : Ignores i (D.awayMark S i hn).send := by
  intro x a
  apply ext_weight
  rintro ⟨j,y⟩
  by_cases hj : j=i
  · simp [awayMark,localMark,send,FiniteLaw.bind,offSite,hj]
  simp [awayMark,localMark,send,update_of_ne hj]

end Direction
end Astra

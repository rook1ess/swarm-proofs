module
public import Visibility.GroupsMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The growth of the relative entropy along the path is at most proportional
to the relative entropy itself. -/

set_option linter.unusedSectionVars false

namespace Split
open SBM MarkFlow Twin Astra.Binary Leaf Walk
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]
  (M : SBM L) (π : Grouping L C) {n : ℕ} {z d b : ℝ}

theorem gapSq_continuous (w : Msg C) : Continuous fun v : Msg C => gapSq v w :=
  continuous_finsetSum _ fun c _ => ((coord_cont c).sub continuous_const).pow 2

/-- Finitely many messages come close to every message. -/
theorem finite_centres {η : ℝ} (hη : 0 < η) :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (w : I → Msg C) (cell : Msg C → I),
      ∀ v, gapSq v (w (cell v)) ≤ η := by
  classical
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun w : Msg C => {v | gapSq v w < η})
    fun w _ => (isOpen_lt (gapSq_continuous w) continuous_const).mem_nhds (by
      change gapSq w w < η
      simpa [gapSq] using hη)
  have h (v : Msg C) : ∃ w : t, gapSq v w.val < η := by
    have hv := ht (Set.mem_univ v)
    simp only [Set.mem_iUnion,exists_prop] at hv
    obtain ⟨w,hw,hv⟩ := hv
    exact ⟨⟨w,hw⟩,hv⟩
  choose cell hc using h
  exact ⟨t,inferInstance,inferInstance,fun w => w.val,cell,fun v => (hc v).le⟩

theorem gapSq_triangle (u v w : Msg C) : gapSq u w ≤ 2*gapSq u v+2*gapSq v w := by
  unfold gapSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => by
    nlinarith [sq_nonneg ((u.val c-v.val c)-(v.val c-w.val c))]

/-- The typical behaviour of the two posteriors after the thin layer: their
empirical laws stay below the reference, and the second one has hardly moved. -/
def Typical (ref : Msg C → Msg C → ℝ) (ε δ : ℝ) (V : Fin n → Msg C)
    (P Q : FiniteLaw (Labels n L)) : Prop :=
  (∀ u v, ∑ j, edgeKL (M.quotient π) u v (coarse π Q j) ≤ n*(ref u v+ε*gapSq u v)) ∧
  (∀ u v, ∑ j, edgeKL (M.quotient π) u v (coarse π P j) ≤ n*(ref u v+ε*gapSq u v)) ∧
  away π V Q ≤ δ*n

/-- The relative entropies of the marks a vertex would receive. -/
def refs (ref : Msg C → Msg C → ℝ) (P Q : FiniteLaw (Labels n L)) : ℝ :=
  ∑ i, ref (coarse π P i) (coarse π Q i)

/-- The squares of the collective sums, per vertex. -/
def collective {I : Type*} [Fintype I] [DecidableEq I] (cell : Msg C → I) (V : Fin n → Msg C)
    (P Q : FiniteLaw (Labels n L)) : ℝ :=
  1/(n:ℝ)*∑ l, ∑ c, group (fun j => cell (V j)) (coarse π P) (coarse π Q) l c^2

theorem collective_nonneg {I : Type*} [Fintype I] [DecidableEq I] (cell : Msg C → I)
    (V : Fin n → Msg C) (P Q : FiniteLaw (Labels n L)) : 0 ≤ collective π cell V P Q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pairKL_cap [NeZero n] (hd : 0 < d) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) (P Q : FiniteLaw (Labels n L)) :
    pairKL M (M.flatten π) P Q ≤ b^2/d*n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have mean (r : FiniteLaw (Labels n L)) {f : Labels n L → ℝ} (hf : ∀ x, f x ∈ Set.Icc d b) :
      r.expect f ∈ Set.Icc d b :=
    ⟨(r.expect_const d).symm.le.trans (r.expect_mono fun x => (hf x).1),
      (r.expect_mono fun x => (hf x).2).trans_eq (r.expect_const b)⟩
  have h (e : Edge n) : intensityKL (P.expect fun x => M.weights n x e)
      (Q.expect fun x => (M.flatten π).weights n x e) ≤ b^2/d := by
    have hu := mean P (f := fun x => M.weights n x e) fun x => hm _ _
    have hr := mean Q (f := fun x => (M.flatten π).weights n x e) fun x => hw _ _
    apply (KL_upper (hd.trans_le hu.1) (hd.trans_le hr.1)).trans
    apply div_le_div₀ (sq_nonneg b) _ hd hr.1
    apply sq_le_sq' <;> linarith [hu.1,hu.2,hr.1,hr.2]
  have hc : (Fintype.card (Edge n):ℝ) ≤ n^2 := by
    have := edge_sum (n := n) (fun _ _ => 1) fun _ _ => rfl
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at this
    nlinarith
  have hs := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h e
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hb : 0 ≤ b^2/d := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hc hb))
    (show 0 ≤ 1/(n:ℝ) by positivity)
  exact h₁.trans_eq (by field_simp)

theorem apart_cap (P Q : FiniteLaw (Labels n L)) : apart π P Q ≤ 2*n := by
  apply (Finset.sum_le_sum fun i _ => gap_cap _ _).trans_eq
  simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- The predicted edges are paid for by slightly more than the same number of
marks, up to a small share of the distance of the two posteriors and quantities
that are bounded by the relative entropy. -/
theorem drift_point (hd : 0 < d) (hb : d ≤ b) (hm : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hw : ∀ a c, (M.quotient π).kernel a c ∈ Set.Icc d b) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (cell : Msg C → I) (ε δ₀ A : ℝ),
      0 < ε ∧ 0 < δ₀ ∧ 0 < A ∧ ∀ ref : Msg C → Msg C → ℝ, (∀ u v, 0 ≤ ref u v) →
        ∀ δ ≤ δ₀, ∀ {n : ℕ} [NeZero n] (V : Fin n → Msg C)
        (P Q : FiniteLaw (Labels n L)), pairKL M (M.flatten π) P Q ≤
          (1+κ/4)*refs π ref P Q+a*apart π P Q+A*(collective π cell V P Q+hiddenPart M π P+
            classDep π P+classDep π Q+n*hit (fun P => ¬Typical M π ref ε δ V P Q) P) := by
  have hbp := hd.trans_le hb
  let q : ℝ := Fintype.card C
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (Fintype.card_pos (α := C))
  -- the size allowed for the error
  let θ₀ := κ*d/(24*b)
  have hθ₀ : 0 < θ₀ := by positivity
  have e₀ : 6*b*θ₀/d = κ/4 := by simp only [θ₀]; field_simp; ring
  let g := 1+κ/4
  have hg : 0 < g := by positivity
  let K₁ := b^3*q^2/d^2
  let K₂ := q^2*b^4/d^2
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  let ε := a/(3*g)
  have hε : 0 < ε := by positivity
  let σ := a/(3*g*K₁)
  have hσ : 0 < σ := by positivity
  obtain ⟨I,i₁,i₂,w,cell,hcell⟩ := finite_centres (C := C) (η := σ^2/4) (by positivity)
  have hI : 0 < (Fintype.card I:ℝ)+1 := by positivity
  let θ := a/(3*g*K₂*(Fintype.card I+1))
  have hθ : 0 < θ := by positivity
  let K₃ := (2+1/θ₀)/d
  have hK₃ : 0 < K₃ := by positivity
  let A := g/(4*θ)+2*K₃*(1+q^2*b^2)+b^2/d
  have hA : 0 < A := by positivity
  refine ⟨I,i₁,i₂,cell,ε,σ^2/4,A,hε,by positivity,hA,?_⟩
  intro ref hr δ hδ n _ V P Q
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have n₁ := collective_nonneg π cell V P Q
  have n₂ := hiddenPart_nonneg M π P
  have n₃ := classDep_nonneg π P
  have n₄ := classDep_nonneg π Q
  have n₅ := apart_nonneg π P Q
  have n₆ : 0 ≤ refs π ref P Q := Finset.sum_nonneg fun i _ => hr _ _
  by_cases ht : Typical M π ref ε δ V P Q
  · obtain ⟨t₁,t₂,t₃⟩ := ht
    have hs : ∑ j, gapSq (coarse π Q j) (w (cell (V j))) ≤ n*σ^2 := by
      have h₁ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        (gapSq_triangle (coarse π Q j) (V j) (w (cell (V j)))).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcell (V j)) (by norm_num)))
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul] at h₁
      change _ ≤ 2*away π V Q+_ at h₁
      have h₂ := mul_le_mul_of_nonneg_right hδ hn.le
      linarith
    have h₁ := split_bound hd hb hw w (fun j => cell (V j)) (coarse π P) (coarse π Q) ref
      hσ.le hθ t₁ t₂ hs
    have h₂ := pair_reduce M π hd hm hw hθ₀ P Q
    rw [e₀] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ hg.le
    have hz : hit (fun P => ¬Typical M π ref ε δ V P Q) P = 0 := by
      simp only [hit]
      exact ite_eq_right (not_not.mpr ⟨t₁,t₂,t₃⟩)
    rw [hz,mul_zero,add_zero]
    change _ ≤ g*(refs π ref P Q+(ε+(K₁*σ+Fintype.card I*K₂*θ))*apart π P Q+
      1/(4*θ)*collective π cell V P Q) at h₃
    have e₁ : g*ε = a/3 := by simp only [ε]; field_simp
    have e₂ : g*(K₁*σ) = a/3 := by simp only [σ]; field_simp
    have e₃ : g*(Fintype.card I*K₂*θ) ≤ a/3 := by
      have : g*(Fintype.card I*K₂*θ) = a/3*(Fintype.card I/(Fintype.card I+1)) := by
        simp only [θ]
        field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hI).mpr (by linarith))
    have h₄ : g*((ε+(K₁*σ+Fintype.card I*K₂*θ))*apart π P Q) ≤ a*apart π P Q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) n₅
    have h₆ : g*(1/(4*θ)*collective π cell V P Q) ≤ A*collective π cell V P Q := by
      rw [← mul_assoc,mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ n₁
      have : 0 ≤ 2*K₃*(1+q^2*b^2)+b^2/d := by positivity
      simp only [A]
      linarith
    have h₇ : K₃*(2*hiddenPart M π P+q^2*b^2*(2*classDep π P+classDep π Q)) ≤
        A*(hiddenPart M π P+classDep π P+classDep π Q) := by
      have hx : 2*K₃*(1+q^2*b^2) ≤ A := by
        have : 0 ≤ g/(4*θ)+b^2/d := by positivity
        simp only [A]
        linarith
      have hy := mul_le_mul_of_nonneg_right hx
        (show 0 ≤ hiddenPart M π P+classDep π P+classDep π Q by positivity)
      apply le_trans _ hy
      have hqb : 0 ≤ q^2*b^2 := by positivity
      rw [← sub_nonneg]
      have e : 2*K₃*(1+q^2*b^2)*(hiddenPart M π P+classDep π P+classDep π Q)-
          K₃*(2*hiddenPart M π P+q^2*b^2*(2*classDep π P+classDep π Q)) =
          K₃*(2*(q^2*b^2*hiddenPart M π P)+2*classDep π P+2*classDep π Q+
            q^2*b^2*classDep π Q) := by ring
      rw [e]
      positivity
    change pairKL M (M.flatten π) P Q ≤ g*_+K₃*_ at h₂
    have h₈ := h₂.trans (add_le_add h₃ h₇)
    have e₄ : g*(refs π ref P Q+(ε+(K₁*σ+Fintype.card I*K₂*θ))*apart π P Q+
        1/(4*θ)*collective π cell V P Q) = g*refs π ref P Q+
        g*((ε+(K₁*σ+Fintype.card I*K₂*θ))*apart π P Q)+
        g*(1/(4*θ)*collective π cell V P Q) := by ring
    rw [e₄] at h₈
    have e₅ : A*(collective π cell V P Q+hiddenPart M π P+classDep π P+classDep π Q) =
        A*collective π cell V P Q+A*(hiddenPart M π P+classDep π P+classDep π Q) := by ring
    rw [e₅]
    change _ ≤ g*refs π ref P Q+_+_
    linarith
  · have hz : hit (fun P => ¬Typical M π ref ε δ V P Q) P = 1 := by
      simp only [hit]
      exact ite_eq_left ht
    rw [hz,mul_one]
    have h₁ := pairKL_cap M π hd hm hw P Q
    have h₃ : b^2/d*n ≤ A*n := by
      refine mul_le_mul_of_nonneg_right ?_ hn.le
      have : 0 ≤ g/(4*θ)+2*K₃*(1+q^2*b^2) := by positivity
      simp only [A]
      linarith
    have h₄ : 0 ≤ A*(collective π cell V P Q+hiddenPart M π P+classDep π P+classDep π Q) := by
      positivity
    have h₅ : 0 ≤ (1+κ/4)*refs π ref P Q := by positivity
    have h₆ : 0 ≤ a*apart π P Q := by positivity
    linarith

end Split
end Visibility

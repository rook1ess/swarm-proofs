module
public import Visibility.CubicKL
public import Visibility.Polarization
public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The relative entropy of a pair against the relative entropies of two single
marks. What is left over only involves finitely many collective sums. -/

namespace Split
open Real SBM Walk Leaf
variable {C : Type*} [Fintype C] (N : SBM C) {d b : ℝ}

def gapSq (u v : Msg C) : ℝ := ∑ c, (u.val c-v.val c)^2

theorem gapSq_nonneg (u v : Msg C) : 0 ≤ gapSq u v := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The relative entropy of an edge towards a vertex with message `w`. -/
def edgeKL (u v w : Msg C) : ℝ := intensityKL (N.link u w) (N.link v w)

variable {N}

theorem field_mem (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (a : C) (v : Msg C) :
    N.field a v ∈ Set.Icc d b := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hw a c).1 (v.property.1 c)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hw a c).2 (v.property.1 c)
  rw [← Finset.mul_sum,v.property.2,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem link_mem (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (u v : Msg C) :
    N.link u v ∈ Set.Icc d b := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (field_mem hw c v).1 (u.property.1 c)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (field_mem hw c v).2 (u.property.1 c)
  rw [← Finset.sum_mul,u.property.2,one_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem link_diff (u v w : Msg C) :
    N.link u w-N.link v w = ∑ c, (u.val c-v.val c)*N.field c w := by
  simp only [link,sub_mul,Finset.sum_sub_distrib]

theorem link_sq (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (u v w : Msg C) :
    (N.link u w-N.link v w)^2 ≤ b^2*Fintype.card C*gapSq u v := by
  rw [link_diff]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have h : ∑ c, N.field c w^2 ≤ Fintype.card C*b^2 := by
    apply (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (hd.le.trans (field_mem hw c w).1)
      (field_mem hw c w).2 2).trans_eq
    simp
  exact (mul_le_mul_of_nonneg_left h (gapSq_nonneg u v)).trans_eq (by ring)

theorem field_sq (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (a : C) (v w : Msg C) :
    (N.field a v-N.field a w)^2 ≤ b^2*Fintype.card C*gapSq v w := by
  have he : N.field a v-N.field a w = ∑ c, (v.val c-w.val c)*N.kernel a c := by
    simp only [field,linearTest,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have h : ∑ c, N.kernel a c^2 ≤ Fintype.card C*b^2 := by
    apply (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (hd.le.trans (hw a c).1)
      (hw a c).2 2).trans_eq
    simp
  exact (mul_le_mul_of_nonneg_left h (gapSq_nonneg v w)).trans_eq (by ring)

theorem log_diff {x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    (log x-log y)^2 ≤ (x-y)^2/d^2 := by
  have h {x y : ℝ} (hx : d ≤ x) (hy : d ≤ y) : log x-log y ≤ |x-y|/d := by
    have hp := hd.trans_le hx
    have hq := hd.trans_le hy
    rw [← log_div hp.ne' hq.ne']
    apply (log_le_sub_one_of_pos (div_pos hp hq)).trans
    rw [show x/y-1 = (x-y)/y by field_simp]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hq.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd hy)
  have h₁ := h hx hy
  have h₂ := h hy hx
  rw [abs_sub_comm] at h₂
  rw [← div_pow,← sq_abs ((x-y)/d),abs_div,abs_of_pos hd]
  exact sq_le_sq' (by linarith) h₁

/-- The logarithmic ratio towards a message. -/
def tilt (N : SBM C) (u v w : Msg C) : ℝ := log (N.link u w)-log (N.link v w)

theorem tilt_sq (hd : 0 < d) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b) (u v w : Msg C) :
    tilt N u v w^2 ≤ b^2*Fintype.card C/d^2*gapSq u v := by
  apply (log_diff hd (link_mem hw u w).1 (link_mem hw v w).1).trans
  exact (div_le_div_of_nonneg_right (link_sq hd hw u v w) (sq_nonneg d)).trans_eq (by ring)

/-- The ratio moves little when the message moves little. -/
theorem tilt_move (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (u v w w' : Msg C) : (tilt N u v w-tilt N u v w')^2 ≤
      4*b^4*Fintype.card C^2/d^4*(gapSq u v*gapSq w w') := by
  have hp (u w : Msg C) := hd.trans_le (link_mem hw u w).1
  have hbp := hd.trans_le hb
  let q : ℝ := Fintype.card C
  have hq : 1 ≤ q := by
    have : Nonempty C := N.inhabited
    exact Nat.one_le_cast.mpr (Fintype.card_pos (α := C))
  have he : tilt N u v w-tilt N u v w' =
      log (N.link u w*N.link v w')-log (N.link v w*N.link u w') := by
    rw [tilt,tilt,log_mul (hp _ _).ne' (hp _ _).ne',log_mul (hp _ _).ne' (hp _ _).ne']
    ring
  have hm (u v w w' : Msg C) : d^2 ≤ N.link u w*N.link v w' := by
    rw [pow_two]
    exact mul_le_mul (link_mem hw _ _).1 (link_mem hw _ _).1 hd.le (hp _ _).le
  rw [he]
  apply (log_diff (pow_pos hd 2) (hm _ _ _ _) (hm _ _ _ _)).trans
  have h₁ : (∑ c, (u.val c-v.val c)*(N.field c w-N.field c w'))^2 ≤
      gapSq u v*(q*(b^2*q*gapSq w w')) := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (gapSq_nonneg _ _)
    apply (Finset.sum_le_sum fun c _ => field_sq hd hw c w w').trans_eq
    simp [q]
  have h₂ := link_sq hd hw u v w'
  have h₃ : (N.link v w'-N.link v w)^2 ≤ b^2*q*gapSq w w' := by
    rw [N.link_comm v w',N.link_comm v w]
    apply (link_sq hd hw w' w v).trans_eq
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  have hx : N.link u w*N.link v w'-N.link v w*N.link u w' =
      (∑ c, (u.val c-v.val c)*(N.field c w-N.field c w'))*N.link v w' +
        (N.link u w'-N.link v w')*(N.link v w'-N.link v w) := by
    have h : ∑ c, (u.val c-v.val c)*(N.field c w-N.field c w') =
        (N.link u w-N.link v w)-(N.link u w'-N.link v w') := by
      rw [link_diff,link_diff,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h]
    ring
  rw [hx,show (d^2)^2 = d^4 by ring,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hg := gapSq_nonneg u v
  have hg' := gapSq_nonneg w w'
  have hl : N.link v w'^2 ≤ b^2 := pow_le_pow_left₀ (hp _ _).le (link_mem hw _ _).2 2
  have h₄ : ((∑ c, (u.val c-v.val c)*(N.field c w-N.field c w'))*N.link v w')^2 ≤
      b^4*q^2*(gapSq u v*gapSq w w') := by
    rw [mul_pow]
    exact (mul_le_mul h₁ hl (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have h₅ : ((N.link u w'-N.link v w')*(N.link v w'-N.link v w))^2 ≤
      b^4*q^2*(gapSq u v*gapSq w w') := by
    rw [mul_pow]
    exact (mul_le_mul h₂ h₃ (sq_nonneg _) (by positivity)).trans_eq (by ring)
  nlinarith [sq_nonneg ((∑ c, (u.val c-v.val c)*(N.field c w-N.field c w'))*N.link v w' -
    (N.link u w'-N.link v w')*(N.link v w'-N.link v w))]

section sums
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_abs_mul (a b : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, a i j*b i j ≤ √(∑ i, ∑ j, a i j^2)*√(∑ i, ∑ j, b i j^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n × Fin n))
    (fun z => a z.1 z.2) (fun z => b z.1 z.2)
  simpa only [Fintype.sum_prod_type] using h

/-- The collective sum over the vertices sent to one centre. -/
def group (κ : Fin n → I) (U V : Fin n → Msg C) (l : I) (c : C) : ℝ :=
  ∑ j, if κ j = l then (U j).val c-(V j).val c else 0

/-- The mixed term of all pairs, for messages rounded to finitely many centres. -/
theorem cross_bound (hd : 0 < d) (hb : d ≤ b) (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (w : I → Msg C) (κ : Fin n → I) (U V : Fin n → Msg C) {σ θ : ℝ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hm : ∑ j, gapSq (V j) (w (κ j)) ≤ n*σ^2) :
    ∑ i, ∑ j, (N.link (U i) (U j)-N.link (U i) (V j))*tilt N (U i) (V i) (V j) ≤
      n*(2*b^3*Fintype.card C^2/d^2*σ+
        Fintype.card I*(Fintype.card C^2*b^4/d^2)*θ)*∑ i, gapSq (U i) (V i)+
      1/(2*θ)*∑ l, ∑ c, group κ U V l c^2 := by
  have hbp := hd.trans_le hb
  let q : ℝ := Fintype.card C
  let g := ∑ i, gapSq (U i) (V i)
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ => gapSq_nonneg _ _
  have hq : 1 ≤ q := by
    have : Nonempty C := N.inhabited
    exact Nat.one_le_cast.mpr (Fintype.card_pos (α := C))
  let a := fun i j => N.link (U i) (U j)-N.link (U i) (V j)
  have ha (i j) : a i j = ∑ c, ((U j).val c-(V j).val c)*N.field c (U i) := by
    change N.link _ _-N.link _ _ = _
    rw [N.link_comm (U i) (U j),N.link_comm (U i) (V j),link_diff]
  have ha₂ (i j) : a i j^2 ≤ b^2*q*gapSq (U j) (V j) := by
    change (N.link _ _-N.link _ _)^2 ≤ _
    rw [N.link_comm (U i) (U j),N.link_comm (U i) (V j)]
    exact link_sq hd hw _ _ _
  -- the rounding of the message
  have h₁ : ∑ i, ∑ j, a i j*(tilt N (U i) (V i) (V j)-tilt N (U i) (V i) (w (κ j))) ≤
      n*(2*b^3*q^2/d^2*σ)*g := by
    have hr (i j) : (a i j*(tilt N (U i) (V i) (V j)-tilt N (U i) (V i) (w (κ j))))  ≤
        √(gapSq (U i) (V i))*√(gapSq (V j) (w (κ j)))*√(gapSq (U j) (V j))*
          (2*b^3*q^2/d^2) := by
      apply le_trans (le_abs_self _)
      rw [← Real.sqrt_sq_eq_abs,mul_pow]
      have h := mul_le_mul (ha₂ i j) (tilt_move hd hb hw (U i) (V i) (V j) (w (κ j)))
        (sq_nonneg _) (by have := gapSq_nonneg (U j) (V j); positivity)
      apply (Real.sqrt_le_sqrt h).trans
      have h₀ := gapSq_nonneg (U i) (V i)
      have h₀' := gapSq_nonneg (V j) (w (κ j))
      have h₀'' := gapSq_nonneg (U j) (V j)
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      have e₁ := Real.sq_sqrt h₀
      have e₂ := Real.sq_sqrt h₀'
      have e₃ := Real.sq_sqrt h₀''
      rw [mul_pow,mul_pow,mul_pow,e₁,e₂,e₃]
      change b^2*q*gapSq (U j) (V j)*(4*b^4*q^2/d^4*(gapSq (U i) (V i)*gapSq (V j) (w (κ j)))) ≤ _
      have hk : b^2*q*(4*b^4*q^2/d^4) ≤ (2*b^3*q^2/d^2)^2 := by
        rw [show b^2*q*(4*b^4*q^2/d^4) = 4*b^6*q^3/d^4 by ring,
          show (2*b^3*q^2/d^2)^2 = 4*b^6*q^4/d^4 by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by norm_num)) (by positivity)
      have := mul_le_mul_of_nonneg_left hk
        (show 0 ≤ gapSq (U i) (V i)*gapSq (V j) (w (κ j))*gapSq (U j) (V j) by positivity)
      linarith
    apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hr i j).trans
    have he : ∑ i, ∑ j, √(gapSq (U i) (V i))*√(gapSq (V j) (w (κ j)))*√(gapSq (U j) (V j))*
        (2*b^3*q^2/d^2) =
        (∑ i, √(gapSq (U i) (V i)))*(∑ j, √(gapSq (V j) (w (κ j)))*√(gapSq (U j) (V j)))*
          (2*b^3*q^2/d^2) := by
      rw [Finset.sum_mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    have h₂ : ∑ i, √(gapSq (U i) (V i)) ≤ √n*√g := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n)) (fun _ => 1)
        (fun i => √(gapSq (U i) (V i)))
      simpa [Real.sq_sqrt (gapSq_nonneg _ _),g] using h
    have h₃ : ∑ j, √(gapSq (V j) (w (κ j)))*√(gapSq (U j) (V j)) ≤ √n*σ*√g := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun j => √(gapSq (V j) (w (κ j)))) (fun j => √(gapSq (U j) (V j)))
      simp only [Real.sq_sqrt (gapSq_nonneg _ _)] at h
      apply h.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
      apply (Real.sqrt_le_sqrt hm).trans_eq
      rw [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq hσ]
    have hs : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hs' : √g*√g = g := Real.mul_self_sqrt hg
    have h₄ := mul_le_mul h₂ h₃ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h₅ : √n*√g*(√n*σ*√g) = n*σ*g := by
      calc
        _ = (√(n:ℝ)*√(n:ℝ))*σ*(√g*√g) := by ring
        _ = _ := by rw [hs,hs']
    rw [h₅] at h₄
    exact (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring)
  -- finitely many collective sums
  let A := fun l c => ∑ i, N.field c (U i)*tilt N (U i) (V i) (w l)
  have h₂ : ∑ i, ∑ j, a i j*tilt N (U i) (V i) (w (κ j)) = ∑ l, ∑ c, A l c*group κ U V l c := by
    have he (i j) : a i j*tilt N (U i) (V i) (w (κ j)) =
        ∑ l, ∑ c, N.field c (U i)*tilt N (U i) (V i) (w l)*
          (if κ j = l then (U j).val c-(V j).val c else 0) := by
      rw [Finset.sum_eq_single (κ j) (fun l _ hl => by simp [hl.symm]) (by simp),ha,Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [ite_eq_left rfl]; ring
    simp only [he]
    have hs (i) : ∑ j, ∑ l, ∑ c, N.field c (U i)*tilt N (U i) (V i) (w l)*
        (if κ j = l then (U j).val c-(V j).val c else 0) =
        ∑ l, ∑ c, N.field c (U i)*tilt N (U i) (V i) (w l)*group κ U V l c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [group,Finset.mul_sum]
    simp only [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  have hA (l c) : A l c^2 ≤ n*(b^4*q/d^2*g) := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    have e₁ : ∑ i, N.field c (U i)^2 ≤ n*b^2 := by
      apply (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hd.le.trans (field_mem hw c (U i)).1)
        (field_mem hw c (U i)).2 2).trans_eq
      simp
    have e₂ : ∑ i, tilt N (U i) (V i) (w l)^2 ≤ b^2*q/d^2*g := by
      apply (Finset.sum_le_sum fun i _ => tilt_sq hd hw (U i) (V i) (w l)).trans_eq
      rw [← Finset.mul_sum]
    exact (mul_le_mul e₁ e₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
      (by ring)
  have h₃ : ∑ l, ∑ c, A l c*group κ U V l c ≤
      n*(Fintype.card I*(q^2*b^4/d^2)*θ)*g+1/(2*θ)*∑ l, ∑ c, group κ U V l c^2 := by
    have he (l c) : A l c*group κ U V l c ≤
        θ*(n*(b^4*q/d^2*g))+1/(2*θ)*group κ U V l c^2 := by
      have h := mul_le_mul_of_nonneg_left (hA l c) hθ.le
      have h' : A l c*group κ U V l c ≤ θ/2*A l c^2+1/(2*θ)*group κ U V l c^2 := by
        have e := sq_nonneg (θ*A l c-group κ U V l c)
        have e' : θ/2*A l c^2+1/(2*θ)*group κ U V l c^2-A l c*group κ U V l c =
            (θ*A l c-group κ U V l c)^2/(2*θ) := by field_simp; ring
        have := div_nonneg e (by positivity : 0 ≤ 2*θ)
        linarith
      have h'' : 0 ≤ θ*A l c^2 := by positivity
      linarith
    apply (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun c _ => he l c).trans_eq
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    change (Fintype.card I:ℝ)*(q*(θ*(n*(b^4*q/d^2*g))))+_ = _
    ring
  have hf : ∑ i, ∑ j, (N.link (U i) (U j)-N.link (U i) (V j))*tilt N (U i) (V i) (V j) =
      ∑ i, ∑ j, a i j*(tilt N (U i) (V i) (V j)-tilt N (U i) (V i) (w (κ j)))+
        ∑ i, ∑ j, a i j*tilt N (U i) (V i) (w (κ j)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change a i j*_ = _
      ring
  rw [hf,h₂]
  apply (add_le_add h₁ h₃).trans_eq
  ring

/-- All pairs against single marks with a reference family of messages. -/
theorem split_bound [NeZero n] (hd : 0 < d) (hb : d ≤ b)
    (hw : ∀ a c, N.kernel a c ∈ Set.Icc d b)
    (w : I → Msg C) (κ : Fin n → I) (U V : Fin n → Msg C) (R : Msg C → Msg C → ℝ)
    {ε σ θ : ℝ} (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hV : ∀ u v, ∑ j, edgeKL N u v (V j) ≤ n*(R u v+ε*gapSq u v))
    (hU : ∀ u v, ∑ j, edgeKL N u v (U j) ≤ n*(R u v+ε*gapSq u v))
    (hm : ∑ j, gapSq (V j) (w (κ j)) ≤ n*σ^2) :
    1/(n:ℝ)*∑ e : Edge n, intensityKL (N.link (U e.val.1) (U e.val.2))
      (N.link (V e.val.1) (V e.val.2)) ≤
      ∑ i, R (U i) (V i)+(ε+(b^3*Fintype.card C^2/d^2*σ+
        Fintype.card I*(Fintype.card C^2*b^4/d^2)*θ))*∑ i, gapSq (U i) (V i)+
      1/(4*θ)*(1/(n:ℝ)*∑ l, ∑ c, group κ U V l c^2) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp (u w : Msg C) : 0 < N.link u w := hd.trans_le (link_mem hw u w).1
  let φ := fun i j => intensityKL (N.link (U i) (U j)) (N.link (V i) (V j))
  have hφ (i j) : 0 ≤ φ i j := KL_nonneg (hp _ _) (hp _ _)
  have he := edge_sum φ fun i j => by
    change intensityKL _ _ = intensityKL _ _
    rw [N.link_comm (U i),N.link_comm (V i)]
  have h₀ : 0 ≤ ∑ i, φ i i := Finset.sum_nonneg fun i _ => hφ i i
  have hk (i j) : φ i j = edgeKL N (U i) (V i) (V j)+edgeKL N (U j) (V j) (U i)+
      (N.link (U i) (U j)-N.link (U i) (V j))*tilt N (U i) (V i) (V j) := by
    simp only [φ,edgeKL,intensityKL,tilt]
    rw [N.link_comm (U j) (U i),N.link_comm (V j) (U i)]
    ring
  have h₁ : ∑ i, ∑ j, edgeKL N (U i) (V i) (V j) ≤
      ∑ i, n*(R (U i) (V i)+ε*gapSq (U i) (V i)) := Finset.sum_le_sum fun i _ => hV _ _
  have h₂ : ∑ i, ∑ j, edgeKL N (U j) (V j) (U i) ≤
      ∑ i, n*(R (U i) (V i)+ε*gapSq (U i) (V i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => hU _ _
  have h₃ := cross_bound hd hb hw w κ U V hσ hθ hm
  have hs : ∑ i, ∑ j, φ i j = ∑ i, ∑ j, edgeKL N (U i) (V i) (V j)+
      ∑ i, ∑ j, edgeKL N (U j) (V j) (U i)+
      ∑ i, ∑ j, (N.link (U i) (U j)-N.link (U i) (V j))*tilt N (U i) (V i) (V j) := by
    simp only [hk,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h₁ h₂
  have hf : ∑ e : Edge n, φ e.val.1 e.val.2 ≤ n*(∑ i, R (U i) (V i)+
      (ε+(b^3*Fintype.card C^2/d^2*σ+Fintype.card I*(Fintype.card C^2*b^4/d^2)*θ))*
        ∑ i, gapSq (U i) (V i))+1/(4*θ)*∑ l, ∑ c, group κ U V l c^2 := by
    have hz : 0 ≤ n*(Fintype.card I*(Fintype.card C^2*b^4/d^2)*θ)*∑ i, gapSq (U i) (V i) := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => gapSq_nonneg (U i) (V i)
      positivity
    have hq : 1/(2*θ)*(∑ l, ∑ c, group κ U V l c^2) =
        2*(1/(4*θ)*∑ l, ∑ c, group κ U V l c^2) := by
      field_simp
      ring
    rw [hq,show 2*b^3*(Fintype.card C:ℝ)^2/d^2 = 2*(b^3*Fintype.card C^2/d^2) by ring] at h₃
    revert h₁ h₂ h₃ hz he hs
    generalize b^3*(Fintype.card C:ℝ)^2/d^2 = K₁
    generalize (Fintype.card C:ℝ)^2*b^4/d^2 = K₂
    generalize 1/(4*θ)*∑ l, ∑ c, group κ U V l c^2 = Z
    generalize ∑ i, gapSq (U i) (V i) = G
    generalize ∑ i, R (U i) (V i) = A
    intro h₁ h₂ h₃ hz he hs
    nlinarith only [h₁,h₂,h₃,he,hs,h₀,hz]
  have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ 1/(n:ℝ) by positivity)
  apply hg.trans_eq
  field_simp

end sums
end Split
end Visibility

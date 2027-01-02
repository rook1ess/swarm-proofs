module
public import Visibility.RateNext
public import Visibility.BoundedScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The hidden part after a path of visible vertices is bounded by the second minors
of the matrix of the path.
-/
namespace Inside
open MeasureTheory SBM Leaf Walk Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K : ℝ} {k : ℕ}

/-- All second minors of a path. -/
def minors (M : SBM L) (p : Children L k) : ℝ := ∑ i : L × L, ∑ a : L × L, |minor M p i a|

omit [Fintype C] [DecidableEq C] in
theorem minors_nonneg (p : Children L k) : 0 ≤ minors M p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem minor_le (p : Children L k) (i a : L × L) : |minor M p i a| ≤ minors M p :=
  (Finset.single_le_sum (f := fun a => |minor M p i a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun i => ∑ a, |minor M p i a|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem minors_sq (p : Children L k) :
    minors M p^2 ≤ (Fintype.card L:ℝ)^4*∑ i : L × L, ∑ a : L × L, minor M p i a^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ((L × L) × (L × L))))
    (f := fun z => |minor M p z.1 z.2|)
  simp only [sq_abs,Fintype.sum_prod_type (fun z : (L × L) × (L × L) => |minor M p z.1 z.2|),
    Fintype.sum_prod_type (fun z : (L × L) × (L × L) => minor M p z.1 z.2^2)] at h
  apply h.trans_eq
  congr 1
  simp only [Finset.card_univ,Fintype.card_prod]
  push_cast
  ring

/-- The least ratio of an entry to the sum of all entries. -/
def share (L : Type u) [Fintype L] (d b : ℝ) : ℝ := (d/b)^2/(Fintype.card L:ℝ)^2

theorem value_left (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (p : Children L k)
    (u u' v : Msg L) : d/b*value M p u' v ≤ value M p u v := by
  have hb : 0 < b := (M.link_pos u v).trans_le (link_box M hw u v).2
  have hW := (weight_pos M p v).le
  have h₁ := link_box M hw u (send M p v)
  have h₂ := link_box M hw u' (send M p v)
  unfold value
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  calc
    d*(Walk.weight M p v*M.link u' (send M p v)) = Walk.weight M p v*(d*M.link u' (send M p v)) := by
      ring
    _ ≤ Walk.weight M p v*(M.link u (send M p v)*b) := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁.1 h₂.2 (M.link_pos _ _).le (M.link_pos _ _).le) hW
    _ = _ := by ring

theorem value_right (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (p : Children L k)
    (u v v' : Msg L) : d/b*value M p u v' ≤ value M p u v := by
  rw [← value_flip M p v' u,← value_flip M p v u]
  exact value_left hw (flip p) v v' u

theorem value_floor (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (p : Children L k)
    (u v : Msg L) : share L d b*total M p ≤ value M p u v := by
  have hb : 0 < b := (M.link_pos u v).trans_le (link_box M hw u v).2
  obtain ⟨c,-⟩ := SBM.some_pos u
  have : Nonempty L := ⟨c⟩
  have hq : 0 < (Fintype.card L:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h (i a : L) : (d/b)^2*entry M p i a ≤ value M p u v := by
    calc
      _ = d/b*(d/b*value M p (vertex i) (vertex a)) := by
        rw [Walk.entry]
        ring
      _ ≤ d/b*value M p (vertex i) v :=
        mul_le_mul_of_nonneg_left (value_right hw p _ v _) (by positivity)
      _ ≤ _ := value_left hw p u _ v
  have hs : (d/b)^2*total M p ≤ (Fintype.card L:ℝ)^2*value M p u v := by
    unfold Walk.total
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : L, (Fintype.card L:ℝ)*value M p u v := Finset.sum_le_sum fun i _ => by
        rw [Finset.mul_sum]
        apply (Finset.sum_le_sum fun a _ => h i a).trans_eq
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
  unfold share
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (value M p u v)]
  exact hs

theorem share_pos (hd : 0 < d) (hb : 0 < b) [Nonempty L] : 0 < share L d b := by
  have hq : 0 < (Fintype.card L:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold share
  positivity

/-! ### Class messages on a path -/

theorem send_class (he : M.Equitable π) {p : Children L k} (hp : ∀ i, blur M π (p i) = p i)
    {v : Msg L} (hv : blur M π v = v) : blur M π (send M p v) = send M p v := by
  induction k with
  | zero => exact hv
  | succ k ih => exact attach_class he (hp 0) (ih fun i => hp i.succ)

theorem field_class (he : M.Equitable π) {u : Msg L} (hu : blur M π u = u) {c i : L}
    (h : π.val i = π.val c) : M.field i u = M.field c u := by
  rw [← hu]
  unfold blur
  rw [M.field_lift π he,M.field_lift π he,h]

theorem value_field (p : Children L k) (c : L) (v : Msg L) :
    value M p (vertex c) v = Walk.weight M p v*M.field c (send M p v) := row_field M p v c

theorem value_class (he : M.Equitable π) {p : Children L k} (hp : ∀ i, blur M π (p i) = p i)
    {v : Msg L} (hv : blur M π v = v) {c i : L} (h : π.val i = π.val c) :
    value M p (vertex i) v = value M p (vertex c) v := by
  rw [value_field,value_field,field_class he (send_class he hp hv) h]

theorem value_sum (p : Children L k) (u v : Msg L) :
    value M p u v = ∑ a, v.val a*value M p u (vertex a) := by
  rw [← Rate.row_linear]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- A difference of products of entries is a sum of second minors. -/
theorem minor_expand (p : Children L k) (f h : L → ℝ) (c i : L) :
    (∑ a, f a*entry M p c a)*(∑ e, h e*entry M p i e)-
      (∑ a, f a*entry M p i a)*(∑ e, h e*entry M p c e) =
      ∑ a, ∑ e, f a*h e*minor M p (c,i) (a,e) := by
  simp only [Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  unfold minor
  ring

theorem minor_bound (p : Children L k) {f h : L → ℝ} {α β : ℝ} (hf : ∑ a, |f a| ≤ α)
    (hh : ∑ a, |h a| ≤ β) (c i : L) :
    |∑ a, ∑ e, f a*h e*minor M p (c,i) (a,e)| ≤ α*β*minors M p :=
  two_sum hf hh (fun a e => minor_le p (c,i) (a,e)) (minors_nonneg p)

/-- Rows of the same class differ by the hidden part, up to second minors. -/
theorem row_gap (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    {p : Children L k} (hp : ∀ i, blur M π (p i) = p i) (v : Msg L) {c i : L}
    (h : π.val i = π.val c) :
    |value M p (vertex c) v-value M p (vertex i) v| * (share L d b*total M p) ≤
      rough M π v*minors M p := by
  let q := blur M π v
  have hq : blur M π q = q := blur_blur M π v
  let τ := value M p (vertex c) q
  have hτ : value M p (vertex i) q = τ := value_class he hp hq h
  have h₁ (j : L) : value M p (vertex j) v-value M p (vertex j) q =
      ∑ a, hide M π v.val a*entry M p j a := by
    rw [value_sum p _ v,value_sum p _ q,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (sub_mul _ _ _).symm
  have h₂ (j : L) : value M p (vertex j) q = ∑ e, q.val e*entry M p j e := value_sum p _ q
  have h₃ : (value M p (vertex c) v-value M p (vertex i) v)*τ =
      ∑ a, ∑ e, hide M π v.val a*q.val e*minor M p (c,i) (a,e) := by
    rw [← minor_expand,← h₁,← h₁,← h₂,← h₂,hτ]
    ring
  have h₄ := minor_bound (M := M) p (hide_rough (M := M) (π := π) v).le (msg_abs q).le c i
  rw [← h₃,abs_mul,mul_one] at h₄
  have h₅ : share L d b*total M p ≤ |τ| := (value_floor hd hw p _ q).trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)).trans h₄

/-- The hidden part of a class message times a nearly constant vector. -/
theorem hide_class {x : Msg L} (hx : blur M π x = x) {z : L → ℝ} {δ : ℝ} (c : L)
    (h : ∀ i, π.val i = π.val c → |z c-z i| ≤ δ) :
    |hide M π (fun i => x.val i*z i) c| ≤ x.val c*δ := by
  let P := (M.coarsePrior π).weight (π.val c)
  have hP : 0 < P := M.coarse_pos π _
  have h₁ : x.val c = M.prior.weight c*((∑ i, if π.val i = π.val c then x.val i else 0)/P) := by
    conv_lhs => rw [← hx]
    rfl
  have h₂ : hide M π (fun i => x.val i*z i) c = M.prior.weight c*
      ((∑ i, if π.val i = π.val c then x.val i*(z c-z i) else 0)/P) := by
    have h₃ : (∑ i, if π.val i = π.val c then x.val i*(z c-z i) else 0) =
        (∑ i, if π.val i = π.val c then x.val i else 0)*z c-
          ∑ i, if π.val i = π.val c then x.val i*z i else 0 := by
      rw [Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by split <;> ring
    rw [h₃]
    unfold hide
    change x.val c*z c-M.prior.weight c*(_/P) = _
    rw [h₁]
    ring
  have h₄ : |∑ i, if π.val i = π.val c then x.val i*(z c-z i) else 0| ≤
      (∑ i, if π.val i = π.val c then x.val i else 0)*δ := by
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hi
      rw [abs_mul,abs_of_nonneg (x.property.1 i)]
      exact mul_le_mul_of_nonneg_left (h i hi) (x.property.1 i)
    · simp
  rw [h₂,abs_mul,abs_div,abs_of_pos (M.full c),abs_of_pos hP,h₁]
  calc
    _ ≤ M.prior.weight c*((∑ i, if π.val i = π.val c then x.val i else 0)*δ/P) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₄ hP.le) (M.full c).le
    _ = _ := by ring

end Inside
end Visibility

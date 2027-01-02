module

public import Astra.GraphRow

@[expose] public section
noncomputable section
namespace Astra.Model
open FiniteLaw
variable {L Y : Type*} [Fintype L] [Fintype Y] (M : Model L)
  {n : ℕ} [NeZero n] (p r : FiniteLaw (Labels n L))

def jointMean (i j : Fin n) := p.expect fun x => M.kernel (x i) (x j)
def defect := (uniform (Fin n)).expect fun i => (uniform (Fin n)).expect fun j =>
  (M.jointMean p i j - M.proxy p i j)^2
def drift := (uniform (Fin n)).expect fun i => (uniform (Fin n)).expect fun j =>
  (M.jointMean r i j - M.jointMean p i j)^2
def move (i : Fin n) := ∑ a : L,
  (r.expect (fun x => M.kernel (x i) a) - p.expect (fun x => M.kernel (x i) a))^2
def shifts := (uniform (Fin n)).expect (M.move p r)

omit [NeZero n] in
theorem move_bound (i : Fin n) (a : L) :
    (r.expect (fun x => M.kernel (x i) a) - p.expect (fun x => M.kernel (x i) a))^2 ≤
    M.move p r i :=
  Finset.single_le_sum (s := Finset.univ) (f := fun b =>
    (r.expect (fun x => M.kernel (x i) b) - p.expect (fun x => M.kernel (x i) b))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

omit [NeZero n] in
theorem proxy_shift (i j : Fin n) :
    (M.proxy r i j - M.proxy p i j)^2 ≤ 2*(M.move p r i + M.move p r j) := by
  let c := r.expect fun z => p.expect fun x => M.kernel (x i) (z j)
  have h₁ : (M.proxy r i j-c)^2 ≤ M.move p r i := by
    unfold proxy c
    rw [← expect_sub]
    exact (r.sq_expect_le_expect_sq _).trans ((r.expect_mono fun z =>
      M.move_bound p r i (z j)).trans_eq (r.expect_const _))
  have h₂ : (c-M.proxy p i j)^2 ≤ M.move p r j := by
    unfold c proxy
    rw [swap_expect r p, swap_expect p p (fun z x => M.kernel (x i) (z j)),← expect_sub]
    have he (x z : Labels n L) := M.symmetric (x i) (z j)
    simp_rw [he]
    exact (p.sq_expect_le_expect_sq _).trans ((p.expect_mono fun z =>
      M.move_bound p r j (z i)).trans_eq (p.expect_const _))
  nlinarith only [h₁,h₂,sq_nonneg (M.proxy r i j+M.proxy p i j-2*c)]

theorem drift_bound : M.drift p r ≤ 4*(M.defect p + M.defect r + 2*(M.shifts p r+M.shifts p r)) := by
  let u := uniform (Fin n)
  have he (i j : Fin n) :
      (M.jointMean r i j - M.jointMean p i j)^2 ≤
        4*((M.jointMean p i j-M.proxy p i j)^2 + (M.jointMean r i j-M.proxy r i j)^2 +
          2*(M.move p r i + M.move p r j)) := by
    have h (a b c d : ℝ) : (b-a)^2 ≤ 4*((a-c)^2+(b-d)^2+(d-c)^2) := by
      nlinarith only [sq_nonneg (a-c+b-d),sq_nonneg (a-c-b+d+(d-c)),sq_nonneg (d-c)]
    exact (h _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (M.proxy_shift p r i j)) (by norm_num))
  refine (u.expect_mono fun i => u.expect_mono (he i)).trans_eq ?_
  simp only [expect_add,expect_mul_left,expect_const]
  rfl

theorem shifts_change (K : Labels n L → FiniteLaw Y) :
    p.after K (M.shifts p) = p.after K M.monitor - M.monitor p := by
  have hh (i : Fin n) : p.after K (fun z => M.move p z i) =
      p.after K (fun z => M.tests z i) - M.tests p i := by
    unfold after move tests
    rw [expect_fintype_sum _ (fun a y => ((p.posterior K y).expect
      (fun x => M.kernel (x i) a) - p.expect (fun x => M.kernel (x i) a))^2),
      expect_fintype_sum _ (fun a y => (p.posterior K y).expect
      (fun x => M.kernel (x i) a)^2),← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => p.after_change K (fun x => M.kernel (x i) a)
  unfold after shifts monitor
  rw [swap_expect _ (uniform (Fin n)),swap_expect _ (uniform (Fin n)),← expect_sub]
  exact expect_congr _ hh

theorem drift_edges : ∑ e : Edge n,
    (r.expect (fun x => M.weights n x e) - p.expect (fun x => M.weights n x e))^2 ≤
    (n:ℝ)^2*M.drift p r := by
  let f (i j) := (M.jointMean r i j - M.jointMean p i j)^2
  have hs i j : f i j = f j i := by
    have he (x : Labels n L) := M.symmetric (x i) (x j)
    simp only [f,jointMean,he]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  change ∑ e : Edge n, f e.val.1 e.val.2 ≤
    (n:ℝ)^2*(uniform (Fin n)).expect (fun i => (uniform (Fin n)).expect (f i))
  simp only [expect_uniform,Fintype.card_fin,← Finset.sum_div]
  rw [edge_sum f hs]
  have hi (i j) : 0 ≤ f i j := sq_nonneg _
  have hh := Finset.sum_nonneg (s := Finset.univ) fun (e : Edge n) _ => hi e.val.1 e.val.2
  have hd := Finset.sum_nonneg (s := Finset.univ) fun i _ => hi i i
  field_simp
  linarith

end Astra.Model

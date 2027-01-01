module
public import Mathlib

@[expose] public section
/-!
Lemma 1 for real-valued functions on finite binary merge trees.
A list records the values of f on the leaves in order, with multiplicities.
The inductive predicate specifies precisely the sibling constraint at every
internal node, including the root. No disjoint-cover hypotheses are needed.
-/
namespace TreeTail

abbrev Leaves := List ℝ

noncomputable section

def total (l : Leaves) (f : ℝ → ℝ) : ℝ := (l.map f).sum
def N (l : Leaves) : ℝ := l.length
def high (r x : ℝ) : ℝ := if r < x then 1 else 0
def excess (r x : ℝ) : ℝ := max (x-r) 0
def K (l : Leaves) (r : ℝ) := total l (high r)
def A (l : Leaves) (r : ℝ) := total l (excess r)
def Z (l : Leaves) (r : ℝ) := total l (fun x => x-r)
def mass (l : Leaves) := total l id
def pair (l m : Leaves) (f : ℝ → ℝ → ℝ) := total l (fun x => total m (f x))
def cross (l m : Leaves) := pair l m (fun x y => |x-y|)

/-- A derivation of Tree d l witnesses a nonempty binary tree on l.
The cross sum divided by the product of the two sizes is at most d. -/
inductive Tree (d : ℝ) : Leaves → Prop
  | leaf (x : ℝ) : Tree d [x]
  | join {l m : Leaves} : Tree d l → Tree d m →
      cross l m ≤ d * N l * N m → Tree d (l ++ m)

variable {l m : Leaves} {d : ℝ}

theorem total_mono (l : Leaves) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simpa only [total, List.map_cons, List.sum_cons] using add_le_add (h x) ih

theorem total_add (l : Leaves) (f g : ℝ → ℝ) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem total_sub (l : Leaves) (f g : ℝ → ℝ) :
    total l (fun x => f x - g x) = total l f - total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem total_mul (l : Leaves) (f : ℝ → ℝ) (c : ℝ) :
    total l (fun x => c * f x) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih, mul_add]

theorem total_const (l : Leaves) (c : ℝ) : total l (fun _ => c) = N l * c := by
  simp [total, N, List.sum_replicate, nsmul_eq_mul]

theorem total_one (l : Leaves) : total l (fun _ => 1) = N l := by
  rw [total_const, mul_one]

theorem total_append (l m : Leaves) (f : ℝ → ℝ) :
    total (l ++ m) f = total l f + total m f := by
  simp [total]

theorem pair_mono (l m : Leaves) {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    pair l m f ≤ pair l m g := total_mono l (fun x => total_mono m (h x))

theorem pair_add (l m : Leaves) (f g : ℝ → ℝ → ℝ) :
    pair l m (fun x y => f x y + g x y) = pair l m f + pair l m g := by
  simp only [pair, total_add]

theorem pair_sub (l m : Leaves) (f g : ℝ → ℝ → ℝ) :
    pair l m (fun x y => f x y - g x y) = pair l m f - pair l m g := by
  simp only [pair, total_sub]

theorem pair_product (l m : Leaves) (f g : ℝ → ℝ) :
    pair l m (fun x y => f x * g y) = total l f * total m g := by
  simp only [pair, total_mul]
  rw [show (fun x => f x * total m g) = (fun x => total m g * f x) from
    funext (fun x => mul_comm _ _), total_mul, mul_comm]

theorem cross_append (l m s : Leaves) : cross (l ++ m) s = cross l s + cross m s :=
  total_append _ _ _

theorem cross_swap (l m : Leaves) : cross l m = cross m l := by
  induction l with
  | nil => simp [cross, pair, total, List.sum_replicate]
  | cons x l ih =>
    have h : cross (x :: l) m = total m (fun y => |x-y|) + cross l m := by
      simp [cross, pair, total]
    rw [h, ih]
    simp only [cross, pair, total, List.map_cons, List.sum_cons]
    change _ = total m (fun y => |y-x| + total l (fun z => |y-z|))
    rw [total_add]
    simp only [total, abs_sub_comm x]

theorem n_add (l m : Leaves) : N (l ++ m) = N l + N m := by simp [N]

theorem Tree.pos (h : Tree d l) : 0 < N l := by
  induction h with
  | leaf x => simp [N]
  | join _ _ _ ih jh => rw [n_add]; exact add_pos ih jh

theorem Tree.self_bound (h : Tree d l) (hd : 0 ≤ d) :
    cross l l ≤ d * N l * N l := by
  induction h with
  | leaf x => simpa [N, cross, pair, total] using hd
  | @join l m _ _ hcross ih jh =>
    rw [cross_append, cross_swap l (l ++ m), cross_swap m (l ++ m),
        cross_append, cross_append, cross_swap m l, n_add]
    linarith only [ih, jh, hcross]

theorem stats (l : Leaves) (r : ℝ) : 0 ≤ A l r ∧ 0 ≤ K l r ∧ K l r ≤ N l := by
  have z : total l (fun _ => 0) = 0 := by rw [total_const, mul_zero]
  constructor
  · unfold A
    rw [← z]
    exact total_mono l fun x => le_max_right _ _
  constructor
  · unfold K
    rw [← z]
    exact total_mono l fun x => by unfold high; split <;> norm_num
  · unfold K
    rw [← total_one l]
    exact total_mono l fun x => by unfold high; split <;> norm_num

theorem z_mass (l : Leaves) (r : ℝ) : Z l r = mass l - N l * r := by
  unfold Z mass
  rw [total_sub l (fun x => x) (fun _ => r), total_const]; rfl

theorem low_cross (l m : Leaves) (r : ℝ) :
    A l r * (N m-K m r) + (N l-K l r) * A m r ≤ cross l m := by
  have h : ∀ x y : ℝ, excess r x * (1-high r y) + (1-high r x) * excess r y ≤ |x-y| := by
    intro x y
    unfold high excess
    simp only [max_def]
    split_ifs <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  have hh := pair_mono l m h
  simpa only [pair_add, pair_product, total_sub, total_one, A, K, cross] using hh

theorem high_cross (l m : Leaves) (r : ℝ) :
    A l r * N m + (N l-K l r-K l r) * A m r ≤ cross l m := by
  have h : ∀ x y : ℝ, excess r x * 1 + (1-high r x-high r x) * excess r y ≤ |x-y| := by
    intro x y
    unfold high excess
    simp only [max_def]
    split_ifs <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  have hh := pair_mono l m h
  simpa only [pair_add, pair_product, total_sub, total_one, A, K, cross] using hh

theorem global_cross (l : Leaves) (r : ℝ) :
    2 * (N l * A l r - K l r * Z l r) ≤ cross l l := by
  have h : ∀ x y : ℝ, excess r x * 1 + 1 * excess r y -
      high r x * (y-r) - (x-r) * high r y ≤ |x-y| := by
    intro x y
    unfold high excess
    simp only [max_def]
    split_ifs <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  have hh := pair_mono l l h
  simp only [pair_sub, pair_add, pair_product, total_one] at hh
  unfold A K Z cross
  linarith only [hh]

/-- The child with more than half of its leaves above threshold can be
charged directly to the sibling if that sibling has at most half.
Compare the sibling's excess to d times its size. -/
theorem charge (hm : Tree d m) (r : ℝ) (hr : N l ≤ 2 * K l r)
    (hs : 2 * K m r ≤ N m) (h : cross l m ≤ d * N l * N m) :
    A l r ≤ 2 * d * K l r := by
  apply le_of_mul_le_mul_right _ hm.pos
  rcases le_total (A m r) (d * N m) with hv | hv
  · have p := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hv)
    linarith only [p, high_cross l m r, h]
  · have p := mul_nonneg (sub_nonneg.mpr (stats l r).2.2) (sub_nonneg.mpr hv)
    have q := mul_nonneg (stats l r).1 (sub_nonneg.mpr hs)
    linarith only [p, q, low_cross l m r, h]

/-- Sparse case. Induction on the derivation replaces the selection and
covering argument by two local estimates, one for each child. -/
theorem Tree.sparse (h : Tree d l) (r : ℝ) (hs : 2 * K l r ≤ N l) :
    A l r ≤ 2 * d * K l r := by
  induction h with
  | leaf x =>
    by_cases hx : r < x
    · simp [K, total, N, high, hx] at hs
    · simp [A, K, total, high, hx, excess, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
  | @join l m hl hm hc ih jh =>
    have ha : K (l ++ m) r = K l r + K m r := total_append l m (high r)
    have hb : A (l ++ m) r = A l r + A m r := total_append l m (excess r)
    rw [ha, n_add] at hs
    rw [ha, hb, mul_add]
    apply add_le_add
    · rcases le_total (2 * K l r) (N l) with hp | hp
      · exact ih hp
      · exact charge hm r hp (by linarith only [hs, hp]) hc
    · rcases le_total (2 * K m r) (N m) with hp | hp
      · exact jh hp
      · apply charge hl r hp (by linarith only [hs, hp])
        rw [cross_swap]
        linarith only [hc]

/-- The upper-tail bound in a division-free form. -/
theorem Tree.tail (h : Tree d l) (hd : 0 ≤ d) (r : ℝ) :
    A l r ≤ 2 * d * K l r + max (Z l r - d * N l) 0 := by
  rcases le_total (2 * K l r) (N l) with hs | hs
  · exact (h.sparse r hs).trans (le_add_of_nonneg_right (le_max_right _ _))
  by_cases hb : A l r ≤ 2 * d * K l r
  · exact hb.trans (le_add_of_nonneg_right (le_max_right _ _))
  have hp : 0 < K l r := by linarith only [hs, h.pos]
  have h₁ := mul_nonneg (sub_nonneg.mpr (stats l r).2.2) (sub_nonneg.mpr (not_le.mp hb).le)
  have h₂ := mul_nonneg (mul_nonneg hd h.pos.le) (sub_nonneg.mpr hs)
  apply le_trans _ (add_le_add_right (le_max_left (Z l r - d * N l) 0) (2 * d * K l r))
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁, h₂, global_cross l r, h.self_bound hd]

def mean (l : Leaves) := mass l / N l

theorem Tree.centered (h : Tree d l) (hd : 0 ≤ d) :
    A l (mean l) / N l ≤ d / 2 := by
  have hz : Z l (mean l) = 0 := by
    rw [z_mass, mean, mul_div_cancel₀ _ h.pos.ne', sub_self]
  have hg := global_cross l (mean l)
  rw [hz, mul_zero, sub_zero] at hg
  apply (div_le_iff₀ h.pos).2
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [hg, h.self_bound hd]

/-- Lemma 1. A/N is the average positive part above r, K/N is the
fraction strictly above r, and the two parts have the same hypotheses. -/
theorem lemma_one (h : Tree d l) (hd : 0 ≤ d) :
    A l (mean l) / N l ≤ d / 2 ∧
    ∀ r : ℝ, A l r / N l ≤ 2*d * (K l r / N l) + max (mean l - r - d) 0 := by
  refine ⟨h.centered hd, fun r => ?_⟩
  apply (div_le_iff₀ h.pos).2
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h.pos.ne', max_mul_of_nonneg _ _ h.pos.le,
      zero_mul, sub_mul, sub_mul, mean, div_mul_cancel₀ _ h.pos.ne', mul_comm r]
  simpa only [z_mass] using h.tail hd r

#print axioms Tree.sparse
#print axioms Tree.tail
#print axioms Tree.centered
#print axioms lemma_one

end
end TreeTail
end

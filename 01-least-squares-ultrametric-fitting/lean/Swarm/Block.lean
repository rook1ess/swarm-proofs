module
public import Swarm.Tree

@[expose] public section
/-!
A finite-step version of the two-coordinate tail bound.
Rows can have different sizes. The hypotheses concern the trees on individual
rows and the tree on the list of their means. In the application, the latter
comes from the common column tree by averaging the sibling inequalities.
-/
namespace TreeTail
noncomputable section
variable {α β : Type} {l : Leaves} {b : List Leaves}
def ev (u : List α) (f : α → ℝ) := (u.map f).sum / (u.length : ℝ)
def F (l : Leaves) (r : ℝ) := ev l (excess r)
def J (b : List Leaves) (r : ℝ) := ev b (fun l => F l r)
def means (b : List Leaves) : Leaves := b.map mean
def mu (b : List Leaves) := mean (means b)
abbrev delta : ℝ := 1/12

theorem ev_mono (u : List α) {f g : α → ℝ} (h : ∀ x ∈ u, f x ≤ g x) :
    ev u f ≤ ev u g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem ev_const (u : List α) (hu : u ≠ []) (c : ℝ) :
    ev u (fun _ => c) = c := by
  have hn : (u.length : ℝ) ≠ 0 := by simpa using hu
  simp [ev, List.sum_replicate, nsmul_eq_mul, mul_comm, hn]

theorem ev_add (u : List α) (f g : α → ℝ) :
    ev u (fun x => f x + g x) = ev u f + ev u g := by
  unfold ev
  rw [← add_div]
  congr 1
  induction u with
  | nil => simp
  | cons x u ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

theorem ev_sub (u : List α) (f g : α → ℝ) :
    ev u (fun x => f x - g x) = ev u f - ev u g := by
  unfold ev
  rw [← sub_div]
  congr 1
  induction u with
  | nil => simp
  | cons x u ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

theorem ev_mul (u : List α) (c : ℝ) (f : α → ℝ) :
    ev u (fun x => c * f x) = c * ev u f := by
  unfold ev
  rw [← mul_div_assoc]
  congr 1
  induction u with
  | nil => simp
  | cons x u ih => simp only [List.map_cons, List.sum_cons]; rw [ih, mul_add]

theorem ev_map (u : List α) (f : α → β) (g : β → ℝ) :
    ev (u.map f) g = ev u (fun x => g (f x)) := by simp [ev, Function.comp_def]

theorem mean_map (u : List α) (f : α → ℝ) : mean (u.map f) = ev u f := by
  simp [mean, N, mass, total, ev]

theorem Tree.nonempty {d : ℝ} (h : Tree d l) : l ≠ [] := by
  intro he
  have hn := h.pos
  simp [he, N] at hn

def flipVal (x : ℝ) := 1-x
def flipRow (l : Leaves) := l.map flipVal

theorem total_map (l : Leaves) (f g : ℝ → ℝ) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total, Function.comp_def]

theorem Tree.flip {d : ℝ} (h : Tree d l) : Tree d (flipRow l) := by
  induction h with
  | leaf x => exact Tree.leaf (flipVal x)
  | @join l m h₁ h₂ hc ih jh =>
    unfold flipRow
    rw [List.map_append]
    refine Tree.join ih jh ?_
    have hxy : ∀ x y, |flipVal x - flipVal y| = |x-y| := by
      intro x y
      unfold flipVal
      rw [show 1-x-(1-y) = -(x-y) by ring, abs_neg]
    simpa only [cross, pair, total_map, hxy, N, List.length_map] using hc

theorem mean_flip (h : l ≠ []) : mean (flipRow l) = 1-mean l := by
  unfold flipRow
  rw [mean_map]
  unfold flipVal
  rw [ev_sub, ev_const l h]
  rfl

theorem F_step (h : Tree delta l) (r t : ℝ) (ht : 0 ≤ t) :
    (2*delta+t) * F l (r+t) ≤ 2*delta * F l r + t * excess (r+t+delta) (mean l) := by
  have dec : F l (r+t) + t * ev l (high (r+t)) ≤ F l r := by
    unfold F
    rw [← ev_mul, ← ev_add]
    apply ev_mono
    intro x _
    unfold excess high
    simp only [max_def]
    split_ifs <;> linarith
  have u : F l (r+t) ≤ 2*delta * ev l (high (r+t)) + excess (r+t+delta) (mean l) := by
    unfold excess
    rw [show mean l - (r+t+delta) = mean l - (r+t) - delta by ring]
    exact (lemma_one h (by norm_num [delta])).2 (r+t)
  have hh := mul_le_mul_of_nonneg_left u ht
  unfold delta at *
  linarith only [hh, dec]

theorem F_center (h : Tree delta l) (r : ℝ) :
    F l r ≤ delta / 2 + excess r (mean l) := by
  have h₁ : F l r ≤ F l (mean l) + excess r (mean l) := by
    have e : ev l (fun x => excess (mean l) x + excess r (mean l)) =
        F l (mean l) + excess r (mean l) := by
      rw [ev_add, ev_const l h.nonempty]; rfl
    rw [← e]
    apply ev_mono
    intro x _
    simp only [excess, max_def]
    split_ifs <;> linarith
  exact h₁.trans (add_le_add_left (h.centered (by norm_num [delta])) _)

structure Block (b : List Leaves) : Prop where
  row : ∀ l ∈ b, Tree delta l
  outer : Tree delta (means b)
  unit : ∀ l ∈ b, ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1

theorem Block.ne (h : Block b) : b ≠ [] := by
  intro he
  apply h.outer.nonempty
  simp [means, he]

theorem mu_ev (b : List Leaves) : mu b = ev b mean := mean_map b mean

theorem Block.step (h : Block b) (r t : ℝ) (ht : 0 ≤ t) :
    (2*delta+t)*J b (r+t) ≤ 2*delta*J b r + t*F (means b) (r+t+delta) := by
  have g := ev_mono b (fun l hl => F_step (h.row l hl) r t ht)
  rw [ev_mul, ev_add, ev_mul, ev_mul] at g
  unfold J F means
  rw [ev_map]
  exact g

theorem Block.center (h : Block b) (r : ℝ) :
    J b r ≤ delta + excess r (mu b) := by
  have g := ev_mono b (fun l hl => F_center (h.row l hl) r)
  rw [ev_add, ev_const b h.ne] at g
  have q := F_center h.outer r
  unfold F means at q
  rw [ev_map] at q
  unfold mu means J
  exact g.trans ((add_le_add_right q (delta/2)).trans (le_of_eq (by ring)))

theorem mean_nonneg (h : ∀ x ∈ l, 0 ≤ x) (he : l ≠ []) : 0 ≤ mean l := by
  have q := ev_mono l (f := fun _ => 0) (g := id) h
  rw [ev_const l he] at q
  exact q

theorem Block.means_nn (h : Block b) : ∀ x ∈ means b, 0 ≤ x := by
  intro x hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  exact mean_nonneg (fun t ht => (h.unit l hl t ht).1) (h.row l hl).nonempty

theorem F_bound (hx : ∀ x ∈ l, 0 ≤ x) {r : ℝ} (hr : 0 ≤ r) : F l r ≤ mean l := by
  change ev l (excess r) ≤ ev l id
  apply ev_mono
  intro x hh
  exact max_le (sub_le_self _ hr) (hx x hh)

theorem Block.bound (h : Block b) {r : ℝ} (hr : 0 ≤ r) : J b r ≤ mu b := by
  rw [mu_ev]
  exact ev_mono b fun l hl => F_bound (fun x hx => (h.unit l hl x hx).1) hr

theorem Block.flip (h : Block b) : Block (b.map flipRow) := by
  constructor
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact (h.row a ha).flip
  · have he : means (b.map flipRow) = flipRow (means b) := by
      simp only [means, flipRow, List.map_map]
      apply List.map_congr_left
      intro l hl
      exact mean_flip (h.row l hl).nonempty
    rw [he]
    exact h.outer.flip
  · intro l hl x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,k⟩ := h.unit a ha z hz
    unfold flipVal
    constructor <;> linarith

theorem Block.mu_flip (h : Block b) : mu (b.map flipRow) = 1-mu b := by
  rw [mu_ev, mu_ev, ev_map]
  have he : b.map (fun l => mean (flipRow l)) = b.map (fun l => 1 - mean l) :=
    List.map_congr_left fun l hl => mean_flip (h.row l hl).nonempty
  rw [← ev_const b h.ne 1, ← ev_sub]
  unfold ev
  rw [he]

theorem Block.J_flip (h : Block b) :
    J b (2/3) = mu b - 2/3 + J (b.map flipRow) (1/3) := by
  rw [mu_ev, J, J, ev_map, ← ev_const b h.ne (2/3), ← ev_sub, ← ev_add]
  suffices hx : ∀ l ∈ b,
      F l (ev b (fun _ => 2/3)) = mean l - 2/3 + F (flipRow l) (1/3) by
    unfold ev at *
    rw [List.map_congr_left hx]
  rw [ev_const b h.ne]
  intro l hl
  change ev l (excess (2/3)) = ev l id - 2/3 + ev (l.map flipVal) (excess (1/3))
  rw [ev_map]
  have e : ev l (fun x => x - 2/3 + excess (1/3) (flipVal x)) =
      ev l id - 2/3 + ev l (fun x => excess (1/3) (flipVal x)) := by
    rw [ev_add, ev_sub, ev_const l (h.row l hl).nonempty]; rfl
  rw [← e]
  congr 1
  funext x
  simp only [excess, flipVal, max_def]
  split_ifs <;> linarith

/-- Coupled finite-step comparison for the joint and outer excesses. -/
theorem Block.steps (h : Block b) (r t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (he : (2*delta+t)*c = 2*delta) (hr : mu b ≤ r + 2*delta)
    (n : ℕ) :
    F (means b) (r+n*t+delta) ≤ c^n * F (means b) (r+delta) ∧
    J b (r+n*t) ≤ c^n * (J b r + n*(1-c)*F (means b) (r+delta)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u : ℝ := r+n*t
    have hu : r ≤ u := le_add_of_nonneg_right (by positivity)
    have hden : 0 < 2*delta+t := by unfold delta; linarith
    have hm := F_step h.outer (u+delta) t ht
    have h0 : excess (u+delta+t+delta) (mean (means b)) = 0 := by
      apply max_eq_right
      change mu b - (u+delta+t+delta) ≤ 0
      linarith
    rw [h0, mul_zero, add_zero, show u+delta+t = u+t+delta by ring] at hm
    have hy : F (means b) (u+t+delta) ≤ c^(n+1) * F (means b) (r+delta) := by
      apply le_of_mul_le_mul_left _ hden
      apply hm.trans
      rw [pow_succ', ← mul_assoc, ← mul_assoc, he, mul_assoc (2*delta) (c^n)]
      exact mul_le_mul_of_nonneg_left ih.1 (by norm_num [delta] : (0:ℝ) ≤ 2*delta)
    rw [Nat.cast_succ, show r+((n:ℝ)+1)*t = u+t by dsimp [u]; ring]
    refine ⟨hy, ?_⟩
    have hx : J b (u+t) ≤ c * J b u + (1-c)*F (means b) (u+t+delta) := by
      apply le_of_mul_le_mul_left _ hden
      apply (h.step u t ht).trans
      rw [mul_add, ← mul_assoc, he, ← mul_assoc (2*delta+t) (1-c),
          show (2*delta+t)*(1-c) = t by linarith only [he]]
    apply hx.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ih.2 hc)
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc'))).trans
    exact le_of_eq (by rw [pow_succ]; ring)

theorem small_mean (h : Block b) (hu : mu b ≤ 1/3) :
    J b (2/3) ≤ 3/10 * mu b := by
  have hp := mean_nonneg h.means_nn h.outer.nonempty
  change 0 ≤ mu b at hp
  have g := (h.steps (1/6) (1/8) (4/7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [delta]) (by unfold delta; linarith only [hu]) 4).2
  norm_num [delta] at g
  have f := F_bound h.means_nn (r := 1/4) (by norm_num)
  change F (means b) (1/4) ≤ mu b at f
  linarith only [g, hp, f, h.bound (r := 1/6) (by norm_num)]

theorem middle_mean (h : Block b) (hl : 1/3 ≤ mu b) (hu : mu b ≤ 5/6) :
    J b (2/3) ≤ 3/10 * mu b := by
  have g := h.center (2/3)
  unfold delta excess at g
  rw [max_def] at g
  split at g <;> linarith only [hl,hu,g]

theorem large_mean (h : Block b) (hl : 5/6 ≤ mu b) (hu : mu b ≤ 11/12) :
    J b (2/3) ≤ 3/10 * mu b := by
  let a := b.map flipRow
  have ha : Block a := h.flip
  have he : mu a = 1-mu b := h.mu_flip
  have g := (ha.steps 0 (1/30) (5/6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [delta]) (by unfold delta; linarith only [hl, he]) 10).2
  norm_num [delta] at g
  have f : F (means a) (1/12) ≤ delta/2 + excess (1/12) (mu a) := F_center ha.outer _
  unfold delta excess at f
  rw [max_eq_left (by linarith only [hu, he] : 0 ≤ mu a - 1/12)] at f
  rw [h.J_flip]
  change mu b - 2/3 + J a (1/3) ≤ _
  linarith only [g, f, ha.bound (r := 0) le_rfl, hl, hu, he]

theorem lemma_two (h : Block b) (hu : mu b ≤ 11/12) :
    J b (2/3) ≤ 3/10 * mu b := by
  rcases le_total (mu b) (1/3) with hs | hs
  · exact small_mean h hs
  rcases le_total (mu b) (5/6) with hm | hm
  · exact middle_mean h hs hm
  · exact large_mean h hm hu

#print axioms lemma_two
end
end TreeTail
end

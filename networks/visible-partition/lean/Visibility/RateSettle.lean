module
public import Visibility.RateDense
public import Visibility.RateChoose

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
If the hidden part of the predicted edges is large, then suitable densities of
the two kinds of marks make the dependence small compared with the hidden size.
-/
namespace Inside
open MeasureTheory SBM Pin MarkFlow Twin Astra.Binary
universe u v

section sifts
variable {X : Type*} [Fintype X] {S : Type*} [Fintype S] [DecidableEq S]
  {Z : S → Type*} [∀ s, Fintype (Z s)] (H : ∀ s, Side X (Z s))

theorem sift_const (p r : ℝ) : sift H p (fun _ => r) = fun _ => r := by
  funext P
  unfold sift condition
  simp only [expect_const]

theorem sift_mono {F G : Eval X} (h : ∀ P, F P ≤ G P) (p : ℝ) (P : FiniteLaw X) :
    sift H p F P ≤ sift H p G P :=
  expect_mono _ fun _ => expect_mono _ fun _ => h _

theorem sift_above {F : Eval X}
    (h : ∀ (B : Obs S) (P : FiniteLaw X), F P ≤ condition (shown H B).kernel F P) (p : ℝ)
    (P : FiniteLaw X) : F P ≤ sift H p F P := by
  rw [← expect_const (coins fun _ : S => p) (F P)]
  exact expect_mono _ fun B => h B P

end sifts

variable {L C : Type u} [Fintype L] [DecidableEq L] [Nonempty L] [Fintype C] [DecidableEq C]
  [Nonempty C] {M : SBM L} {π : Grouping L C} {d b ρ : ℝ} {n : ℕ} {Y : Type v} [Fintype Y]

omit [DecidableEq L] [Nonempty L] in
theorem across_const (W : Side L Y) (t r : ℝ) (x y : ℝ) :
    across (n := n) W M π t x y (fun _ => r) = (y-x)*r := by
  unfold across
  have h (ζ : ℝ) : W.fullEval M (n := n) t (sift (classMarks π n) ζ fun _ => r) = r := by
    rw [sift_const]
    exact W.full_const M t r
  simp only [h,intervalIntegral.integral_const,smul_eq_mul]

omit [DecidableEq L] [Nonempty L] in
theorem across_below (W : Side L Y) (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    {F : Eval (Labels n L)} {r : ℝ}
    (h : ∀ ζ ∈ Set.Icc x y, r ≤ W.fullEval M t (sift (classMarks π n) ζ F)) :
    (y-x)*r ≤ across W M π t x y F := by
  rw [← across_const (M := M) (π := π) (n := n) W t r x y]
  refine intervalIntegral.integral_mono_on hxy (across_int W t hx hxy hy _)
    (across_int W t hx hxy hy F) fun ζ hζ => ?_
  rw [sift_const]
  exact (W.full_const M t r).trans_le (h ζ hζ)

omit [DecidableEq L] [Nonempty L] in
/-- Two integrals in strict order have a density where the integrands are in strict order. -/
theorem across_lt (W : Side L Y) (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    {F G : Eval (Labels n L)} (h : across W M π t x y F < across W M π t x y G) :
    ∃ ζ ∈ Set.Icc x y, W.fullEval M t (sift (classMarks π n) ζ F) <
      W.fullEval M t (sift (classMarks π n) ζ G) := by
  by_contra hc
  push Not at hc
  have h₁ := intervalIntegral.integral_mono_on hxy (across_int W t hx hxy hy G)
    (across_int W t hx hxy hy F) hc
  exact absurd h (not_lt.mpr h₁)

/-- The hidden energy after marks of both kinds. -/
def level (W : Side L Y) (M : SBM L) (π : Grouping L C) (n : ℕ) (t x y δ : ℝ) : ℝ :=
  across (n := n) W M π t x y (sift (labelMarks L n) δ (energyOf (hiddenFn M π)))

omit [Nonempty C] in
omit [Nonempty L] in
theorem energy_le [NeZero n] (P : FiniteLaw (Labels n L)) :
    energyOf (hiddenFn M π) P ≤ 4*n := by
  have h₁ := (hidden_energy (M := M) (π := π) P).1
  have h₂ := inner₂_le (M := M) (π := π) (emp P)
  have h₃ : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem level_nonneg (W : Side L Y) (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    (δ : ℝ) : 0 ≤ level W M π n t x y δ :=
  (mean_sift (labelMarks L n) (across_mean W t hx hxy hy) δ).nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem level_le [NeZero n] (W : Side L Y) (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < 1) (δ : ℝ) : level W M π n t x y δ ≤ 4*n := by
  have h := (mean_sift (labelMarks L n) (across_mean (M := M) (π := π) W t hx hxy hy) δ).mono
    (F := energyOf (hiddenFn M π)) (G := fun _ => 4*(n:ℝ)) energy_le
  simp only [sift_const] at h
  rw [across_const] at h
  have h₁ : (0:ℝ) ≤ 4*n := by positivity
  have h₂ : y-x ≤ 1 := by linarith
  exact h.trans (mul_le_of_le_one_left h₁ h₂)

/-- The constant of the next estimate. -/
def powerConst (L : Type u) [Fintype L] (b : ℝ) : ℝ :=
  4*b^2*Fintype.card L^2/gain L+8*b^2*Fintype.card L

omit [DecidableEq L] in
theorem powerConst_pos (hb : 1 ≤ b) : 0 < powerConst L b := by
  have h₁ := gain_pos L
  have h₂ : (0:ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have h₃ : 0 < b := zero_lt_one.trans_le hb
  unfold powerConst
  positivity

/-- The hidden part of the predicted edges is bounded by the hidden energy
after marks of both kinds, with about one marked label. -/
theorem power_level [NeZero n] (hM : Margins M d b ρ) (he : M.Equitable π) (hn : 1 < n)
    (W : Side L Y) (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (y-x)*M.hiddenPower π W t n ≤ powerConst L b*level W M π n t x y (1/n) := by
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hn₁
  have hg := gain_pos L
  choose! g' hg' using fun (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1) =>
    label_growth (M := M) (π := π) (n := n) W t hx hxy hy hδ
  obtain ⟨δ,hδ,hs⟩ := early_point (g := level W M π n t x y) hn₁ (fun δ hδ => (hg' δ hδ).1)
    fun δ _ => level_nonneg W t hx hxy hy δ
  have h₀ : 0 < 1/(2*(n:ℝ)) := by positivity
  have h₁ : 1/(n:ℝ) < 1 := by rw [div_lt_one hn₀];exact hn₁
  have hδ₁ : δ ∈ Set.Ioo (0:ℝ) 1 := ⟨h₀.trans hδ.1,hδ.2.trans h₁⟩
  have hm := mean_sift (labelMarks L n) (across_mean (M := M) (π := π) W t hx hxy hy) δ
  have h₂ : (y-x)*M.hiddenPower π W t n ≤
      across W M π t x y (sift (labelMarks L n) δ (Split.hiddenPart M π)) := by
    refine across_below W t hx hxy hy fun ζ _ => ?_
    refine (full_meanfn W M t).mono fun P => ?_
    refine (sift_above (classMarks π n) (F := Split.hiddenPart M π)
      (fun B P => edges_grow _ P) ζ P).trans (sift_mono _ (fun Q => ?_) ζ P)
    exact sift_above (labelMarks L n) (F := Split.hiddenPart M π) (fun B P => edges_grow _ P) δ Q
  have h₃ (P : FiniteLaw (Labels n L)) : Split.hiddenPart M π P ≤
      2*b^2*Fintype.card L^2/n*labelCovs M π P+
        8*b^2*Fintype.card L*energyOf (hiddenFn M π) P := by
    have h₄ := edges_cover hM he P
    have h₅ := mul_le_mul_of_nonneg_left (hidden_energy (M := M) (π := π) P).2
      (show 0 ≤ 8*b^2 by positivity)
    have h₆ : 2*b^2*Fintype.card L^2*(labelCovs M π P/n) =
      2*b^2*Fintype.card L^2/n*labelCovs M π P := by ring
    linarith
  have h₄ := hm.mono h₃
  rw [hm.add,hm.mul,hm.mul] at h₄
  have h₅ := (hg' δ hδ₁).2.trans hs
  have h₆ : across W M π t x y (sift (labelMarks L n) δ (labelCovs M π)) ≤
      2*n*level W M π n t x y (1/n)/gain L := by
    rw [le_div_iff₀ hg,mul_comm]
    exact h₅
  have h₇ : level W M π n t x y δ ≤ level W M π n t x y (1/n) :=
    label_monotone W t hx hxy hy hδ₁ ⟨by positivity,h₁⟩ hδ.2.le
  have h₈ := mul_le_mul_of_nonneg_left h₆
    (show 0 ≤ 2*b^2*Fintype.card L^2/(n:ℝ) by positivity)
  have h₉ := mul_le_mul_of_nonneg_left h₇
    (show 0 ≤ 8*b^2*(Fintype.card L:ℝ) by positivity)
  have h₁₀ : 2*b^2*Fintype.card L^2/(n:ℝ)*(2*n*level W M π n t x y (1/n)/gain L) =
      4*b^2*Fintype.card L^2/gain L*level W M π n t x y (1/n) := by
    field_simp
    ring
  unfold powerConst
  rw [add_mul,← h₁₀]
  exact h₂.trans (h₄.trans (add_le_add h₈ h₉))

/-- At a density of slow growth the dependence is small compared with the hidden energy. -/
theorem slow_cost [NeZero n] (W : Side L Y) (t : ℝ) {x y δ η Q : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < 1) (hδ : δ ∈ Set.Ioo (0:ℝ) 1)
    (hs : gain L*across (n := n) W M π t x y (sift (labelMarks L n) δ (labelCovs M π)) ≤
      η*n*level W M π n t x y δ) (hQ : n*(δ-1/n) ≤ Q) :
    n*across (n := n) W M π t x y
      (sift (labelMarks L n) δ fun P => Side.burden P+(1/n+δ)) ≤
      2*Fintype.card L/gain C+2+2*η/gain L*level W M π n t x y δ+Q := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hg := gain_pos L
  have hg' := gain_pos C
  have hm := mean_sift (labelMarks L n) (across_mean (M := M) (π := π) W t hx hxy hy) δ
  have h₁ (P : FiniteLaw (Labels n L)) : Side.burden P+(1/n+δ) ≤
      (2*Fintype.card L/(n:ℝ)^2*classCovs π P+2/(n:ℝ)^2*labelCovs M π P)+(1/n+δ) := by
    have h := burden_cover M π P
    have h₂ : (2*Fintype.card L*classCovs π P+2*labelCovs M π P)/(n:ℝ)^2 =
      2*Fintype.card L/(n:ℝ)^2*classCovs π P+2/(n:ℝ)^2*labelCovs M π P := by ring
    linarith
  have h₂ := hm.mono h₁
  have h₃ : across W M π t x y (sift (labelMarks L n) δ fun _ => 1/(n:ℝ)+δ) ≤ 1/n+δ := by
    rw [sift_const,across_const]
    have h₀ := hδ.1
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  rw [hm.add (fun P => 2*Fintype.card L/(n:ℝ)^2*classCovs π P+2/(n:ℝ)^2*labelCovs M π P)
      (fun _ => 1/(n:ℝ)+δ),hm.add (fun P => 2*Fintype.card L/(n:ℝ)^2*classCovs π P)
      (fun P => 2/(n:ℝ)^2*labelCovs M π P),hm.mul _ (classCovs π),hm.mul _ (labelCovs M π)] at h₂
  have h₄ : across W M π t x y (sift (labelMarks L n) δ (classCovs π)) ≤ n/gain C := by
    rw [le_div_iff₀ hg',mul_comm]
    exact class_total W t hx hxy hy
  have h₅ : across W M π t x y (sift (labelMarks L n) δ (labelCovs M π)) ≤
      η*n*level W M π n t x y δ/gain L := by
    rw [le_div_iff₀ hg,mul_comm]
    exact hs
  have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*Fintype.card L/(n:ℝ)^2 by positivity)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2/(n:ℝ)^2 by positivity)
  have h₈ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add (add_le_add h₆ h₇) h₃)) hn.le
  apply h₈.trans
  have h₉ : n*(2*Fintype.card L/(n:ℝ)^2*(n/gain C)+2/(n:ℝ)^2*
      (η*n*level W M π n t x y δ/gain L)+(1/n+δ)) =
      2*Fintype.card L/gain C+2+2*η/gain L*level W M π n t x y δ+n*(δ-1/n) := by
    field_simp
    ring
  rw [h₉]
  linarith

/-- The choice of the two densities. -/
theorem settle (hM : Margins M d b ρ) (he : M.Equitable π) {x y w θ : ℝ} (hx : 0 < x)
    (hxy : x < y) (hy : y < 1) (hw : 0 < w) (hw₁ : w < 1) (hθ : 0 < θ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (t : ℝ) {Y : Type v} [Fintype Y] (W : Side L Y),
      B < M.hiddenPower π W t n →
      ∃ (ζ δ : ℝ) (hζ : ζ ∈ Set.Ioo (0:ℝ) 1) (hδ : δ ∈ Set.Ioo (0:ℝ) 1), x ≤ ζ ∧ ζ ≤ y ∧ δ ≤ w ∧
        ((W.append (gate (Side.classNoise π) hζ)).append (gate noisy hδ)).meanDependence M t n+
            (1/n+δ) <
          θ*((W.append (gate (Side.classNoise π) hζ)).append (gate noisy hδ)).fullEval M
            (n := n) t fun P => inner₂ M π (emp P) := by
  have hg := gain_pos L
  have hg' := gain_pos C
  have hc := powerConst_pos (L := L) hM.high
  let η := θ*gain L/8
  have hη : 0 < η := by positivity
  let K := 2*(Fintype.card L:ℝ)/gain C+2
  have hK : 0 < K := by positivity
  let B := 9/(η*w)+4/(θ*η)+4*K/θ
  have hB₁ : 9 ≤ B*(η*w) := by
    have : 9/(η*w) ≤ B := by
      have h₁ : 0 < 4/(θ*η) := by positivity
      have h₂ : 0 < 4*K/θ := by positivity
      unfold B
      linarith
    exact (div_le_iff₀ (by positivity)).mp this
  have hB₂ : 4 ≤ B*(θ*η) := by
    have : 4/(θ*η) ≤ B := by
      have h₁ : 0 < 9/(η*w) := by positivity
      have h₂ : 0 < 4*K/θ := by positivity
      unfold B
      linarith
    exact (div_le_iff₀ (by positivity)).mp this
  have hB₃ : 4*K ≤ B*θ := by
    have : 4*K/θ ≤ B := by
      have h₁ : 0 < 9/(η*w) := by positivity
      have h₂ : 0 < 4/(θ*η) := by positivity
      unfold B
      linarith
    exact (div_le_iff₀ hθ).mp this
  have hB : 0 < B := by positivity
  refine ⟨powerConst L b*B/(y-x),?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_natCast_atTop_atTop.eventually_gt_atTop (2/w)]
    with n hn hn₂ _ t Y _ W hP
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hn₁
  have hwn : 1/(n:ℝ) < w/2 := by
    rw [div_lt_iff₀ hw] at hn₂
    rw [div_lt_div_iff₀ hn₀ (by norm_num)]
    linarith
  have h₁ : B ≤ level W M π n t x y (1/n) := by
    have h₂ := power_level hM he hn W t hx hxy.le hy
    rw [div_lt_iff₀ (sub_pos.mpr hxy)] at hP
    have h₃ : powerConst L b*B < powerConst L b*level W M π n t x y (1/n) := by linarith
    exact (lt_of_mul_lt_mul_left h₃ hc.le).le
  choose! g' hg₁ using fun (δ : ℝ) (hδ : δ ∈ Set.Ioo (0:ℝ) 1) =>
    label_growth (M := M) (π := π) (n := n) W t hx hxy.le hy hδ
  obtain ⟨δ,hδ,hs,hb,hr⟩ := slow_point (g := level W M π n t x y) hn₀ hη hB
    (show 1/(n:ℝ) < w by linarith) hw₁ (fun δ hδ => (hg₁ δ hδ).1) h₁
    (level_le W t hx hxy.le hy w) (by
      have h₂ : B*(η*(w/2)) ≤ B*(η*(w-1/n)) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        apply mul_le_mul_of_nonneg_left _ hη.le
        linarith
      linarith)
  have hδ₁ : δ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨(show 0 < 1/(n:ℝ) by positivity).trans_le hδ.1,hδ.2.trans hw₁⟩
  let g := level W M π n t x y δ
  have hg₂ : B ≤ g := hb
  have hg₀ : 0 < g := hB.trans_le hg₂
  have hQ : n*(δ-1/n) ≤ θ/4*g := by
    have h₂ : 4*(n*(δ-1/n)) ≤ θ*g := by
      have h₃ : 0 ≤ (n:ℝ)*(δ-1/n) := mul_nonneg hn₀.le (sub_nonneg.mpr hδ.1)
      calc
        _ ≤ B*(θ*η)*(n*(δ-1/n)) := mul_le_mul_of_nonneg_right hB₂ h₃
        _ = θ*(B*(η*n*(δ-1/n))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hθ.le
    linarith
  have h₂ := slow_cost (M := M) (π := π) W t hx hxy.le hy hδ₁ ((hg₁ δ hδ₁).2.trans hs) hQ
  have h₃ : n*across W M π t x y (sift (labelMarks L n) δ fun P => Side.burden P+(1/n+δ)) < θ*g := by
    apply h₂.trans_lt
    have h₄ : 2*η/gain L = θ/4 := by
      unfold η
      field_simp
      norm_num
    have h₅ : K ≤ θ/4*g := by
      have h₆ := mul_le_mul_of_nonneg_left hg₂ hθ.le
      linarith
    rw [h₄]
    change K+θ/4*g+θ/4*g < θ*g
    have h₆ : 0 < θ*g := by positivity
    linarith
  have hm := mean_sift (labelMarks L n) (across_mean (M := M) (π := π) W t hx hxy.le hy) δ
  have h₄ : across W M π t x y (sift (labelMarks L n) δ fun P => Side.burden P+(1/n+δ)) <
      across W M π t x y (sift (labelMarks L n) δ fun P => θ/n*energyOf (hiddenFn M π) P) := by
    rw [hm.mul]
    change _ < θ/n*g
    rw [div_mul_eq_mul_div,lt_div_iff₀ hn₀,mul_comm]
    exact h₃
  obtain ⟨ζ,hζ,h₅⟩ := across_lt W t hx hxy.le hy h₄
  have hζ₁ : ζ ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.trans_le hζ.1,hζ.2.trans_lt hy⟩
  refine ⟨ζ,δ,hζ₁,hδ₁,hζ.1,hζ.2,hδ.2.le,?_⟩
  rw [← dual_full W t hζ₁ hδ₁,← dual_full W t hζ₁ hδ₁] at h₅
  have hV := full_meanfn ((W.append (gate (Side.classNoise π) hζ₁)).append
    (gate (noisy : Side L L) hδ₁)) M (n := n) t
  have h₆ := hV.add Side.burden fun _ => 1/(n:ℝ)+δ
  have h₇ := Side.full_const ((W.append (gate (Side.classNoise π) hζ₁)).append
    (gate (noisy : Side L L) hδ₁)) M (n := n) t (1/(n:ℝ)+δ)
  have h₈ := hV.mono (F := fun P => θ/n*energyOf (hiddenFn M π) P)
    (G := fun P => θ*inner₂ M π (emp P)) fun P => by
      have h := (hidden_energy (M := M) (π := π) P).1
      rw [div_mul_eq_mul_div,div_le_iff₀ hn₀]
      have h' := mul_le_mul_of_nonneg_left h hθ.le
      linarith
  rw [hV.mul θ fun P => inner₂ M π (emp P)] at h₈
  unfold Side.meanDependence
  rw [h₆,h₇] at h₅
  exact h₅.trans_le h₈

end Inside
end Visibility

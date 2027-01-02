module
public import Visibility.PairDrift
public import Visibility.RadiusContinuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Entropy of a general bilinear form, as a convergent series in the coordinates.
The table need not be symmetric. Its entries lie in a fixed interval.
-/
namespace Rate
open Real ReplicaMetric
variable {L : Type*} [Fintype L] {d b r α β F G : ℝ} {A : L → L → ℝ} {D E : Dual L} {k : ℕ}

/-- A functional that vanishes on the coordinates, hence on all affine functions. -/
def Kills (D : Dual L) := ∀ a, D (position a) = 0

theorem price_sum (c : L → ℝ) : price c = ∑ a, c a • position a := by
  ext u
  rw [ContinuousMap.sum_apply]
  rfl

theorem one_sum : (1 : C(Msg L,ℝ)) = ∑ a, position a := by
  ext u
  rw [ContinuousMap.sum_apply]
  exact u.property.2.symm

theorem Kills.price (h : Kills D) (c : L → ℝ) : D (price c) = 0 := by
  rw [price_sum,map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [map_smul,h a,smul_zero]

theorem Kills.one (h : Kills D) : D 1 = 0 := by
  rw [one_sum,map_sum]
  exact Finset.sum_eq_zero fun a _ => h a

theorem Kills.smul (h : Kills D) (c : ℝ) : Kills (c • D) := by
  intro a
  rw [smul_apply,h a,smul_zero]

theorem kills_gap (M : SBM L) {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    Kills (gap μ ν) := by
  intro a
  rw [gap_eval]
  exact sub_eq_zero.mpr ((hm a).trans (hn a).symm)

/-- The bilinear extension of a table. -/
def form (A : L → L → ℝ) : PairTest L :=
  ⟨fun z => ∑ i, z.1.val i * ∑ j, A i j * z.2.val j,
    continuous_finsetSum _ fun i _ => ((coord_cont i).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((coord_cont j).comp continuous_snd))⟩

def tableEntropy (A : L → L → ℝ) : PairTest L :=
  ⟨fun z => Λ (form A z),
    ((continuous_mul_log.comp (form A).continuous).sub (form A).continuous).add
      continuous_const⟩

theorem form_range (h : ∀ i j, A i j ∈ Set.Icc α β) (z : Msg L × Msg L) :
    form A z ∈ Set.Icc α β := by
  have h₁ : Box α β (fun i => linearTest (A i) z.2) := fun i => range_mean (h i) z.2
  have h₂ := range_mean h₁ z.1
  have he : form A z = linearTest (fun i => linearTest (A i) z.2) z.1 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rwa [he]

def away (A : L → L → ℝ) (β : ℝ) : PairTest L :=
  ⟨fun z => 1-form A z/β,continuous_const.sub ((form A).continuous.div_const β)⟩

def gapWeight (A : L → L → ℝ) (β : ℝ) (x y : Fin k → L) := ∏ i, (1-A (x i) (y i)/β)

theorem away_eval (u v : Msg L) :
    away A β (u,v) = ∑ i, u.val i * ∑ j, (1-A i j/β)*v.val j := by
  have he (i : L) : ∑ j, (1-A i j/β)*v.val j = 1-(∑ j, A i j*v.val j)/β := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,v.property.2,div_mul_eq_mul_div,
      ← Finset.sum_div]
  change 1-(∑ i, u.val i * ∑ j, A i j*v.val j)/β = _
  simp only [he,mul_sub,mul_one,Finset.sum_sub_distrib,u.property.2,
    ← mul_div_assoc,← Finset.sum_div]

theorem away_expand (k : ℕ) :
    away A β ^ k = ∑ x : Fin k → L, ∑ y : Fin k → L,
      gapWeight A β x y • tensor (monomial x) (monomial y) := by
  ext ⟨u,v⟩
  simp only [ContinuousMap.pow_apply,away_eval,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,tensor,ContinuousMap.coe_mk,monomial,
    ContinuousMap.prod_apply,position,gapWeight]
  let B := fun a i => (1-A a i/β)*v.val i
  have he : (∑ a, u.val a * ∑ i, B a i)^k =
      ∑ x : Fin k → L, ∏ j, (u.val (x j) * ∑ i, B (x j) i) := by
    rw [← Fintype.prod_sum (fun _ : Fin k => fun a => u.val a * ∑ i, B a i),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply he.trans
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,Fintype.prod_sum (fun j i => B (x j) i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold B
  rw [Finset.prod_mul_distrib]
  ring

omit [Fintype L] in
theorem weight_abs (hα : 0 < α) (h : ∀ i j, A i j ∈ Set.Icc α β) (x y : Fin k → L) :
    |gapWeight A β x y| ≤ (1-α/β)^k := by
  have hi (i) : |1-A (x i) (y i)/β| ≤ 1-α/β := by
    have hh := h (x i) (y i)
    have hp := hα.trans_le (hh.1.trans hh.2)
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hh.2))]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hh.1 hp.le) _
  rw [gapWeight,Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg _) (fun i _ => hi i)

/-- Values of a functional on the monomials, or limits of such values. -/
abbrev Moments (L : Type*) := ∀ k : ℕ, (Fin k → L) → ℝ

def moments (D : Dual L) : Moments L := fun _ x => D (monomial x)

def corr (A : L → L → ℝ) (β : ℝ) (f g : Moments L) (k : ℕ) :=
  ∑ x : Fin k → L, ∑ y : Fin k → L, gapWeight A β x y * (f k x*g k y)

theorem pair_away (k : ℕ) :
    pair D E (away A β ^ k) = corr A β (moments D) (moments E) k := by
  rw [away_expand]
  simp only [map_sum,map_smul,smul_eq_mul,pair_tensor]
  rfl

def Tame (F r : ℝ) (f : Moments L) := ∀ k, ∑ x : Fin k → L, |f k x| ≤ F*r^k

theorem moments_tame (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    Tame (radius D hd b r/d) r (moments D) := fun k => monomial_sum D hd hb hr k

theorem Tame.nonneg {f : Moments L} (h : Tame F r f) : 0 ≤ F := by
  have hh := h 0
  rw [pow_zero,mul_one] at hh
  exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hh

theorem sum_product (f g : Moments L) (k : ℕ) (c : ℝ) (w : (Fin k → L) → (Fin k → L) → ℝ)
    (hw : ∀ x y, |w x y| ≤ c) :
    |∑ x, ∑ y, w x y*(f k x*g k y)| ≤ c*((∑ x, |f k x|)*∑ y, |g k y|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hw x y) (by positivity)

theorem corr_bound {f g : Moments L} (hα : 0 < α) (hb : α ≤ β)
    (h : ∀ i j, A i j ∈ Set.Icc α β)
    (hf : Tame F r f) (hg : Tame G r g) (k : ℕ) :
    |corr A β f g k| ≤ F*G*((1-α/β)*r^2)^k := by
  have hc : 0 ≤ 1-α/β := sub_nonneg.mpr ((div_le_one (hα.trans_le hb)).mpr hb)
  apply (sum_product f g k _ _ (fun x y => weight_abs hα h x y)).trans
  have hh := mul_le_mul (hf k) (hg k) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hf k))
  apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hc k)).trans_eq
  rw [mul_pow,← pow_mul,mul_comm 2 k,pow_mul]
  ring

def tableSeries (A : L → L → ℝ) (β : ℝ) (f g : Moments L) (k : ℕ) :=
  β/(k+1)*(corr A β f g (k+2)-corr A β f g (k+1))

def tableValue (A : L → L → ℝ) (β : ℝ) (f g : Moments L) := ∑' k, tableSeries A β f g k

/-- The common rate of decay of the expansion. -/
def decay (α β r : ℝ) := (1-α/β)*r^2

theorem decay_nonneg (hα : 0 < α) (hb : α ≤ β) (r : ℝ) : 0 ≤ decay α β r :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one (hα.trans_le hb)).mpr hb)) (sq_nonneg _)

theorem series_bound {f g : Moments L} (hα : 0 < α) (hb : α ≤ β) (hr : decay α β r ≤ 1)
    (h : ∀ i j, A i j ∈ Set.Icc α β)
    (hf : Tame F r f) (hg : Tame G r g) (k : ℕ) :
    |tableSeries A β f g k| ≤ 2*β*(F*G)*decay α β r^k := by
  have hc := decay_nonneg hα hb r
  have hn := mul_nonneg hf.nonneg hg.nonneg
  exact remainder_abs hc hr (corr_bound hα hb h hf hg _) (corr_bound hα hb h hf hg _)
    hn (hα.le.trans hb)

theorem series_summable {f g : Moments L} (hα : 0 < α) (hb : α ≤ β) (hr : decay α β r < 1)
    (h : ∀ i j, A i j ∈ Set.Icc α β) (hf : Tame F r f) (hg : Tame G r g) :
    Summable (tableSeries A β f g) :=
  Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one (decay_nonneg hα hb r) hr).summable.mul_left (2*β*(F*G)))
    (fun k => by rw [Real.norm_eq_abs];exact series_bound hα hb hr.le h hf hg k)

def tableCost (α β r : ℝ) := 2*β*(1-decay α β r)⁻¹

theorem value_bound {f g : Moments L} (hα : 0 < α) (hb : α ≤ β) (hr : decay α β r < 1)
    (h : ∀ i j, A i j ∈ Set.Icc α β) (hf : Tame F r f) (hg : Tame G r g) :
    |tableValue A β f g| ≤ tableCost α β r*(F*G) := by
  have hs := (hasSum_geometric_of_lt_one (decay_nonneg hα hb r) hr).mul_left (2*β*(F*G))
  have he := (series_summable hα hb hr h hf hg).hasSum.norm_le_of_bounded hs
    (fun k => by rw [Real.norm_eq_abs];exact series_bound hα hb hr.le h hf hg k)
  rw [Real.norm_eq_abs] at he
  apply he.trans_eq
  unfold tableCost
  ring

def swing (A : L → L → ℝ) (β : ℝ) (k : ℕ) : PairTest L :=
  (β/(k+1)) • (away A β ^ (k+2)-away A β ^ (k+1))

def affineTable (A : L → L → ℝ) (β : ℝ) : PairTest L :=
  1+(β*(log β-1)) • (1-away A β)

theorem away_range (hα : 0 < α) (h : ∀ i j, A i j ∈ Set.Icc α β) (z : Msg L × Msg L) :
    away A β z ∈ Set.Icc (0:ℝ) (1-α/β) := by
  have hh := form_range h z
  have hp := hα.trans_le (hh.1.trans hh.2)
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr hh.2),sub_le_sub_left
    (div_le_div_of_nonneg_right hh.1 hp.le) _⟩

theorem swing_bound (hα : 0 < α) (hb : α ≤ β) (h : ∀ i j, A i j ∈ Set.Icc α β) (k : ℕ) :
    ‖swing A β k‖ ≤ (2*β*1)*(1-α/β)^k := by
  have hp := hα.trans_le hb
  have hc := sub_nonneg.mpr ((div_le_one hp).mpr hb)
  have hc' := sub_le_self (1:ℝ) (div_nonneg hα.le hp.le)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  have hh := away_range hα h z
  have he (m : ℕ) : |(away A β z)^m| ≤ 1*(1-α/β)^m := by
    rw [abs_of_nonneg (pow_nonneg hh.1 _),one_mul]
    exact pow_le_pow_left₀ hh.1 hh.2 _
  rw [Real.norm_eq_abs,swing,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.sub_apply,ContinuousMap.pow_apply,ContinuousMap.pow_apply]
  exact remainder_abs hc hc' (he _) (he _) zero_le_one hp.le

theorem swing_sum (hα : 0 < α) (hb : α ≤ β) (h : ∀ i j, A i j ∈ Set.Icc α β) :
    HasSum (swing A β) (tableEntropy A-affineTable A β) := by
  have hp := hα.trans_le hb
  have hc := sub_nonneg.mpr ((div_le_one hp).mpr hb)
  have hc' := sub_lt_self (1:ℝ) (div_pos hα hp)
  have hs := Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one hc hc').summable.mul_left (2*β*1))
    (swing_bound hα hb h)
  apply hs.hasSum_iff.mpr
  ext z
  have hh := away_range hα h z
  have he := log_series hp (x := away A β z) ⟨hh.1,hh.2.trans_lt hc'⟩
  rw [← ContinuousMap.tsum_apply hs,ContinuousMap.sub_apply]
  have hz : β*(1-away A β z) = form A z := by
    change β*(1-(1-form A z/β)) = _
    rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
  rw [hz] at he
  simp only [swing,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,
    ContinuousMap.pow_apply]
  exact he.tsum_eq

theorem form_tensor (A : L → L → ℝ) :
    form A = ∑ i, ∑ j, A i j • tensor (position i) (position j) := by
  ext ⟨u,v⟩
  simp only [form,ContinuousMap.coe_mk,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,tensor,position,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_form (h : Kills D) : pair D E (form A) = 0 := by
  rw [form_tensor]
  simp only [map_sum,map_smul,pair_tensor,h _,zero_mul,smul_zero,Finset.sum_const_zero]

theorem pair_one (h : Kills D) : pair D E 1 = 0 := by
  have he : (1 : PairTest L) = tensor 1 1 := by
    ext z
    change (1:ℝ) = 1*1
    rw [one_mul]
  rw [he,pair_tensor,h.one,zero_mul]

theorem pair_affine (h : Kills D) : pair D E (affineTable A β) = 0 := by
  have he : (1:PairTest L)-away A β = β⁻¹ • form A := by
    ext z
    change (1:ℝ)-(1-form A z/β) = β⁻¹*form A z
    rw [sub_sub_cancel,div_eq_inv_mul]
  rw [affineTable,he,map_add,map_smul,map_smul,pair_one h,pair_form h,smul_zero,smul_zero,add_zero]

theorem table_eq (hk : Kills D) (hα : 0 < α) (hb : α ≤ β) (h : ∀ i j, A i j ∈ Set.Icc α β) :
    pair D E (tableEntropy A) = tableValue A β (moments D) (moments E) := by
  have hs := (swing_sum hα hb h).map (pair D E) (pair D E).continuous
  rw [map_sub,pair_affine hk,sub_zero] at hs
  rw [tableValue,← hs.tsum_eq]
  apply tsum_congr
  intro k
  simp only [Function.comp_apply,swing,map_smul,map_sub,smul_eq_mul,pair_away]
  rfl

theorem table_bound (hk : Kills D) (hd : 0 < d) (hdb : d ≤ b) (hr : 1 ≤ r)
    (hα : 0 < α) (hb : α ≤ β) (hs : decay α β r < 1) (h : ∀ i j, A i j ∈ Set.Icc α β) :
    |pair D E (tableEntropy A)| ≤
      tableCost α β r*(radius D hd b r/d*(radius E hd b r/d)) := by
  rw [table_eq hk hα hb h]
  exact value_bound hα hb hs h (moments_tame D hd hdb hr) (moments_tame E hd hdb hr)

/-! Uniform convergence in the table when the moments converge one by one. -/

variable {ι : Type*} {l : Filter ι} {f g : ι → Moments L} {f₀ g₀ : Moments L}

def discrepancy (f g f₀ g₀ : Moments L) (k : ℕ) :=
  ∑ x : Fin k → L, ∑ y : Fin k → L, |f k x*g k y-f₀ k x*g₀ k y|

theorem discrepancy_nonneg (f g f₀ g₀ : Moments L) (k : ℕ) : 0 ≤ discrepancy f g f₀ g₀ k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem corr_change {f g f₀ g₀ : Moments L} (hα : 0 < α) (h : ∀ i j, A i j ∈ Set.Icc α β)
    (k : ℕ) :
    |corr A β f g k-corr A β f₀ g₀ k| ≤ (1-α/β)^k*discrepancy f g f₀ g₀ k := by
  unfold corr discrepancy
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (weight_abs hα h x y) (abs_nonneg _)

theorem product_abs {f g : Moments L} (hf : Tame F r f) (hg : Tame G r g) (k : ℕ) :
    (∑ x : Fin k → L, ∑ y : Fin k → L, |f k x*g k y|) ≤ F*G*(r^2)^k := by
  simp only [abs_mul]
  rw [← Finset.sum_mul_sum]
  have hh := mul_le_mul (hf k) (hg k) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hf k))
  apply hh.trans_eq
  rw [← pow_mul,mul_comm 2 k,pow_mul]
  ring

theorem discrepancy_bound {f g f₀ g₀ : Moments L} (hf : Tame F r f) (hg : Tame G r g)
    (hf₀ : Tame F r f₀) (hg₀ : Tame G r g₀) (k : ℕ) :
    discrepancy f g f₀ g₀ k ≤ 2*(F*G)*(r^2)^k := by
  have h₁ := product_abs hf hg k
  have h₂ := product_abs hf₀ hg₀ k
  have hh : discrepancy f g f₀ g₀ k ≤ (∑ x : Fin k → L, ∑ y : Fin k → L, |f k x*g k y|)+
      ∑ x : Fin k → L, ∑ y : Fin k → L, |f₀ k x*g₀ k y| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub _ _
  linarith only [hh,h₁,h₂]

theorem discrepancy_tendsto (hf : ∀ k x, Tendsto (fun i => f i k x) l (𝓝 (f₀ k x)))
    (hg : ∀ k x, Tendsto (fun i => g i k x) l (𝓝 (g₀ k x))) (k : ℕ) :
    Tendsto (fun i => discrepancy (f i) (g i) f₀ g₀ k) l (𝓝 0) := by
  have hh := tendsto_finsetSum (Finset.univ : Finset (Fin k → L)) fun x _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin k → L)) fun y _ =>
      (((hf k x).mul (hg k y)).sub_const (f₀ k x*g₀ k y)).abs
  simpa only [discrepancy,sub_self,abs_zero,Finset.sum_const_zero] using hh

theorem tame_limit [l.NeBot] (hf : ∀ i, Tame F r (f i))
    (h : ∀ k x, Tendsto (fun i => f i k x) l (𝓝 (f₀ k x))) : Tame F r f₀ := by
  intro k
  exact le_of_tendsto (tendsto_finsetSum (Finset.univ : Finset (Fin k → L))
    fun x _ => (h k x).abs) (Eventually.of_forall fun i => hf i k)

theorem table_uniform (hα : 0 < α) (hb : α ≤ β) (hs : decay α β r < 1)
    (hf : ∀ i, Tame F r (f i)) (hg : ∀ i, Tame G r (g i))
    (hf₀ : Tame F r f₀) (hg₀ : Tame G r g₀)
    (hl : ∀ k x, Tendsto (fun i => f i k x) l (𝓝 (f₀ k x)))
    (hl' : ∀ k x, Tendsto (fun i => g i k x) l (𝓝 (g₀ k x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ A : L → L → ℝ, (∀ i j, A i j ∈ Set.Icc α β) →
      |tableValue A β (f i) (g i)-tableValue A β f₀ g₀| ≤ ε := by
  have hp := hα.trans_le hb
  have hc : 0 ≤ 1-α/β := sub_nonneg.mpr ((div_le_one hp).mpr hb)
  have hq := decay_nonneg hα hb r
  have hn : 0 ≤ F*G := mul_nonneg hf₀.nonneg hg₀.nonneg
  let c := 1-α/β
  let T := fun (i : ι) (k : ℕ) => β*(c^(k+2)*discrepancy (f i) (g i) f₀ g₀ (k+2)+
    c^(k+1)*discrepancy (f i) (g i) f₀ g₀ (k+1))
  let B := fun k : ℕ => 4*β*(F*G)*decay α β r^k
  have hT (i k) : 0 ≤ T i k := by
    have h₁ := discrepancy_nonneg (f i) (g i) f₀ g₀ (k+2)
    have h₂ := discrepancy_nonneg (f i) (g i) f₀ g₀ (k+1)
    unfold T c
    positivity
  have hB : Summable B :=
    (hasSum_geometric_of_lt_one hq hs).summable.mul_left (4*β*(F*G))
  have hTB (i k) : T i k ≤ B k := by
    have he (m : ℕ) (hm : k ≤ m) :
        c^m*discrepancy (f i) (g i) f₀ g₀ m ≤ 2*(F*G)*decay α β r^k := by
      have h₁ := mul_le_mul_of_nonneg_left
        (discrepancy_bound (hf i) (hg i) hf₀ hg₀ m) (pow_nonneg hc m)
      have h₂ : decay α β r^m ≤ decay α β r^k := pow_le_pow_of_le_one hq hs.le hm
      calc
        _ ≤ c^m*(2*(F*G)*(r^2)^m) := h₁
        _ = 2*(F*G)*decay α β r^m := by unfold c decay;rw [mul_pow];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    have h₁ := he (k+2) (by omega)
    have h₂ := he (k+1) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le
    apply h₃.trans_eq
    unfold B
    ring
  have hlim : Tendsto (fun i => ∑' k, T i k) l (𝓝 0) := by
    have hh := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := T)
      (g := fun _ : ℕ => (0:ℝ)) hB (fun k => by
        have h₁ := (discrepancy_tendsto hl hl' (k+2)).const_mul (c^(k+2))
        have h₂ := (discrepancy_tendsto hl hl' (k+1)).const_mul (c^(k+1))
        simpa only [mul_zero,add_zero] using (h₁.add h₂).const_mul β)
      (Eventually.of_forall fun i k => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hT i k)]
        exact hTB i k)
    simpa only [tsum_zero] using hh
  filter_upwards [hlim.eventually_lt_const hε] with i hi A hA
  have h₁ := series_summable hα hb hs hA (hf i) (hg i)
  have h₂ := series_summable hα hb hs hA hf₀ hg₀
  have hst : Summable (T i) := Summable.of_nonneg_of_le (hT i) (hTB i) hB
  have hd (k : ℕ) : ‖tableSeries A β (f i) (g i) k-tableSeries A β f₀ g₀ k‖ ≤ T i k := by
    have hu := corr_change (f := f i) (g := g i) (f₀ := f₀) (g₀ := g₀) hα hA (k+2)
    have hv := corr_change (f := f i) (g := g i) (f₀ := f₀) (g₀ := g₀) hα hA (k+1)
    rw [Real.norm_eq_abs,tableSeries,tableSeries,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ β/((k:ℝ)+1))]
    have hw : |corr A β (f i) (g i) (k+2)-corr A β (f i) (g i) (k+1)-
        (corr A β f₀ g₀ (k+2)-corr A β f₀ g₀ (k+1))| ≤
        c^(k+2)*discrepancy (f i) (g i) f₀ g₀ (k+2)+
          c^(k+1)*discrepancy (f i) (g i) f₀ g₀ (k+1) := by
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add hu hv)
    exact mul_le_mul (div_le_self hp.le (le_add_of_nonneg_left (Nat.cast_nonneg _))) hw
      (abs_nonneg _) hp.le
  rw [tableValue,tableValue,← h₁.tsum_sub h₂,← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hst.hasSum hd).trans hi.le

theorem table_continuous {X : Type*} [TopologicalSpace X] {A : X → L → L → ℝ}
    {f g : Moments L} (hc : ∀ i j, Continuous fun x => A x i j)
    (hα : 0 < α) (hb : α ≤ β) (hs : decay α β r < 1)
    (h : ∀ x i j, A x i j ∈ Set.Icc α β) (hf : Tame F r f) (hg : Tame G r g) :
    Continuous fun x => tableValue (A x) β f g := by
  have hk (k : ℕ) : Continuous fun x => corr (A x) β f g k :=
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      (continuous_finsetProd _ fun i _ =>
        continuous_const.sub ((hc (u i) (v i)).div_const β)).mul continuous_const
  apply continuous_tsum (f := fun k x => tableSeries (A x) β f g k)
    (fun k => continuous_const.mul ((hk (k+2)).sub (hk (k+1))))
    ((hasSum_geometric_of_lt_one (decay_nonneg hα hb r) hs).summable.mul_left (2*β*(F*G)))
  intro k x
  rw [Real.norm_eq_abs]
  exact series_bound hα hb hs.le (h x) hf hg k

end Rate
end Visibility

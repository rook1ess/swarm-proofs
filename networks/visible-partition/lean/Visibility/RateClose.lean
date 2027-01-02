module
public import Visibility.RateNear

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The limit of the normalized readouts is affine in the weight and quadratic near
the neutral weight, so it is zero. This contradicts the finite reduction of the
norm to finitely many readouts.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u v
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t : ℝ} {D : Dual L}

def mixRow (M : SBM L) (g : L → ℝ) (w : Msg L) (j : L) := ∑ a, g a*w.val a*M.kernel a j

theorem mix_linear (g : L → ℝ) (w u : Msg L) :
    linearTest (mixRow M g w) u = ∑ a, g a*w.val a*M.field a u := by
  unfold linearTest mixRow SBM.field linearTest
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem mix_attach (g : L → ℝ) (w u : Msg L) :
    linearTest (mixRow M g w) u = M.link w u*linearTest g (attach M w u) := by
  rw [mix_linear]
  unfold linearTest
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hl := (M.link_pos w u).ne'
  change _ = M.link w u*(g a*(w.val a*M.field a u/M.link w u))
  field_simp

theorem mix_tilted (hd : 0 < d) {g : L → ℝ} (hg : Box d b g) (w u : Msg L) :
    linearTest (mixRow M g w) u =
      linearTest g w*linearTest (columnMean M (tilted hd hg w)) u := by
  rw [mix_linear,column_link,SBM.link,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,ratio_weight]

theorem mix_scale (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    {g : L → ℝ} (hg : Box d b g) (w : Msg L) :
    D (lam (mixRow M g w)) = linearTest g w*D (lam (columnMean M (tilted hd hg w))) := by
  apply kills_scale hk (base_pos hd hg w) (base_pos hd (column_box M hw _))
  intro u
  change Λ (linearTest (mixRow M g w) u) = _
  rw [mix_tilted hd hg]

def bent (h : L → ℝ) (c : ℝ) (a : L) := 1+c*(h a-1)

/-- The defect of affinity between the neutral weight and a given weight. -/
def bend (h : L → ℝ) (c : ℝ) : C(Msg L,ℝ) :=
  c • lam h+(1-c) • lam (fun _ : L => 1)-lam (bent h c)

theorem bent_linear (h : L → ℝ) (c : ℝ) (u : Msg L) :
    linearTest (bent h c) u = c*linearTest h u+(1-c)*linearTest (fun _ : L => 1) u := by
  unfold linearTest bent
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem lam_attach (hd : 0 < d) {g : L → ℝ} (hg : Box d b g) (w u : Msg L) :
    lam (mixRow M g w) u = M.link w u*lam g (attach M w u)+
      M.link w u*log (M.link w u)*linearTest g (attach M w u)+(1-M.link w u) := by
  change Λ (linearTest (mixRow M g w) u) = M.link w u*Λ (linearTest g (attach M w u))+_+_
  rw [mix_attach]
  exact lam_scale (M.link_pos w u) (base_pos hd hg _)

theorem bend_step (hd : 0 < d) {h : L → ℝ} (hg : Box d b h) (hg₁ : Box d b (fun _ : L => 1))
    {c : ℝ} (hg₂ : Box d b (bent h c)) (w : Msg L) :
    (childAction M (bend h c)).curry w =
      c • lam (mixRow M h w)+(1-c) • lam (mixRow M (fun _ => 1) w)-lam (mixRow M (bent h c) w) := by
  ext u
  have e₁ := lam_attach (M := M) hd hg w u
  have e₂ := lam_attach (M := M) hd hg₁ w u
  have e₃ := lam_attach (M := M) hd hg₂ w u
  have e₄ := bent_linear h c (attach M w u)
  change M.link w u*(c*lam h (attach M w u)+(1-c)*lam (fun _ : L => 1) (attach M w u)-
    lam (bent h c) (attach M w u)) = c*lam (mixRow M h w) u+
      (1-c)*lam (mixRow M (fun _ => 1) w) u-lam (mixRow M (bent h c) w) u
  rw [e₁,e₂,e₃,e₄]
  ring

theorem lam_one : lam (fun _ : L => 1) = 0 := by
  ext u
  change Λ (linearTest (fun _ : L => 1) u) = 0
  rw [linear_neutral,Λ]
  simp

theorem lam_probe (hd : 0 < d) {g : L → ℝ} (hg : Box d b g) : entropyTest hd g = lam g := by
  ext u
  exact entropyTest_eval hd hg u

variable {ι : Type*} {S : Data M ι} {U : Ultrafilter ι} {hd : 0 < d}
  {ξ : M.Domain} {e : ι → ℝ}

section
variable {R : (L → ℝ) → ℝ}
  (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), ∀ g, Box d b g →
    |S.hat hd b r i (lam g)-R g| ≤ ε)
  (hR' : ∀ {X : Type u} [TopologicalSpace X] {g : X → L → ℝ}, (∀ a, Continuous fun x => g x a) →
    (∀ x, Box d b (g x)) → Continuous fun x => R (g x))

include hR in
theorem read_point {g : L → ℝ} (hg : Box d b g) :
    Tendsto (fun i => S.hat hd b r i (lam g)) U (𝓝 (R g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi g hg).trans_lt (half_lt_self hε)

theorem Close.error_read (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) {x : ι → M.Domain}
    (hx : Tendsto (fun i => radius (errorMap M (S.W i) (S.pos i).le (x i).val) hd b r/
      S.dist hd b r i) U (𝓝 0)) {g : L → ℝ} (hg : Box d b g) :
    Tendsto (fun i => errorMap M (S.W i) (S.pos i).le (x i).val (lam g)/S.dist hd b r i) U
      (𝓝 0) := by
  have : Nonempty L := M.inhabited
  have hh := hx.const_mul (readCost d b r)
  rw [mul_zero] at hh
  apply squeeze_zero_norm _ hh
  intro i
  have hp := h.pos i
  have hk : Kills (errorMap M (S.W i) (S.pos i).le (x i).val) := by
    rw [error_gap M (S.W i) (S.pos i).le (x i).property]
    exact kills_gap M (x i).property ((S.W i).update_prior M (S.pos i).le (x i).property)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (read_bound hk hd hb hr hs hg) hp.le

include hR hR' in
theorem Close.read_affine (h : Close S U hd b r t ξ e) (ht : 0 < t) (hl : d < 1) (hb : 1 < b)
    (hr : 1 < r) (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) (hz' : Interior z) (hB : Bounded M t ξ.val)
    {g : L → ℝ} (hg : Box d b g) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    R (bent g c) = c*R g := by
  have hdb := hl.trans hb
  have hb' := hd.trans hdb
  have hg₁ : Box d b (fun _ : L => 1) := fun _ => ⟨hl.le,hb.le⟩
  have hg₂ : Box d b (bent g c) := by
    intro a
    have h₁ := hg a
    unfold bent
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₁.1 hc.1,mul_nonneg (sub_nonneg.mpr hc.2)
        (sub_nonneg.mpr hl.le)]
    · nlinarith [mul_le_mul_of_nonneg_left h₁.2 hc.1,mul_nonneg (sub_nonneg.mpr hc.2)
        (sub_nonneg.mpr hb.le)]
  let κ := fun a => R (columnMean M (vertex a))
  have hread (v : Msg L) : R (columnMean M v) = ∑ a, v.val a*κ a :=
    h.link_read hR hR' ht hdb hr hs hw hz hz' hB v
  have hlin {y : L → ℝ} (hy : Box d b y) (w : Msg L) :
      linearTest y w*R (columnMean M (tilted hd hy w)) = ∑ a, y a*w.val a*κ a := by
    rw [hread,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc,ratio_weight]
  have hzero (w : Msg L) : c*(∑ a, g a*w.val a*κ a)+(1-c)*(∑ a, 1*w.val a*κ a)-
      ∑ a, bent g c a*w.val a*κ a = 0 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro a _
    unfold bent
    ring
  have h₁ : Tendsto (fun i => ∫ w, S.hat hd b r i ((childAction M (bend g c)).curry w)
      ∂(S.flow i).toMeasure) U (𝓝 0) := by
    have hh := uniform_mean (l := (U : Filter ι)) (P := fun i => (S.flow i).toMeasure)
      (F := fun i w => S.hat hd b r i ((childAction M (bend g c)).curry w)) (Φ := fun _ => 0)
      (fun i => (S.hat hd b r i).continuous.comp (childAction M (bend g c)).curry.continuous)
      continuous_const (fun ε hε => by
        have hq : 0 < ε/(2*b) := by positivity
        filter_upwards [hR _ hq] with i hi w
        have hk := S.hat_kills hd b r i
        have hx {y : L → ℝ} (hy : Box d b y) :
            |S.hat hd b r i (lam (mixRow M y w))-∑ a, y a*w.val a*κ a| ≤ b*(ε/(2*b)) := by
          rw [mix_scale hk hd hw hy,← hlin hy,← mul_sub,abs_mul,abs_of_pos (base_pos hd hy w)]
          exact mul_le_mul (range_mean hy w).2 (hi _ (column_box M hw _)) (abs_nonneg _) hb'.le
        have e₁ := abs_le.mp (hx hg)
        have e₂ := abs_le.mp (hx hg₁)
        have e₃ := abs_le.mp (hx hg₂)
        have e₀ := hzero w
        have he : b*(ε/(2*b)) = ε/2 := by field_simp
        rw [he] at e₁ e₂ e₃
        have c₁ := hc.1
        have c₂ : 0 ≤ 1-c := sub_nonneg.mpr hc.2
        rw [bend_step hd hg hg₁ hg₂,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
          sub_zero,abs_le]
        constructor
        · linarith only [e₀,mul_le_mul_of_nonneg_left e₁.1 c₁,mul_le_mul_of_nonneg_left e₂.1 c₂,
            e₃.2]
        · linarith only [e₀,mul_le_mul_of_nonneg_left e₁.2 c₁,mul_le_mul_of_nonneg_left e₂.2 c₂,
            e₃.1])
      (c := 0) (by simp only [integral_zero];exact tendsto_const_nhds)
    exact hh
  have h₂ {x : ι → M.Domain} (hx : Tendsto (fun i => radius (errorMap M (S.W i) (S.pos i).le
      (x i).val) hd b r/S.dist hd b r i) U (𝓝 0)) :
      Tendsto (fun i => errorMap M (S.W i) (S.pos i).le (x i).val (bend g c)/
        S.dist hd b r i) U (𝓝 0) := by
    have k₁ := (h.error_read hdb.le hr.le hs hx hg).const_mul c
    have k₂ := (h.error_read hdb.le hr.le hs hx hg₁).const_mul (1-c)
    have k₃ := h.error_read hdb.le hr.le hs hx hg₂
    have hh := (k₁.add k₂).sub k₃
    simp only [mul_zero,add_zero,sub_zero] at hh
    refine hh.congr fun i => ?_
    rw [bend,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h₃ := (h.time.mul h₁).add ((h₂ h.rightErr).sub (h₂ h.leftErr))
  rw [mul_zero,sub_zero,add_zero] at h₃
  have h₄ : Tendsto (fun i => S.hat hd b r i (bend g c)) U (𝓝 0) :=
    h₃.congr fun i => (h.hat_eq i (bend g c)).symm
  have h₅ : Tendsto (fun i => S.hat hd b r i (bend g c)) U (𝓝 (c*R g+(1-c)*0-R (bent g c))) := by
    have hh := (((read_point hR hg).const_mul c).add
      (tendsto_const_nhds (x := (1-c)*0))).sub (read_point hR hg₂)
    refine hh.congr fun i => ?_
    rw [bend,map_sub,map_add,map_smul,map_smul,lam_one,map_zero,smul_eq_mul,smul_eq_mul]
  have he := tendsto_nhds_unique h₄ h₅
  rw [mul_zero,add_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

include hR hR' in
theorem Close.read_zero (h : Close S U hd b r t ξ e) (ht : 0 < t) (hl : d < 1) (hb : 1 < b)
    (hr : 1 < r) (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) (hz' : Interior z) (hB : Bounded M t ξ.val)
    {g : L → ℝ} (hg : Box d b g) : R g = 0 := by
  classical
  have hdb := hl.trans hb
  have hb' := hd.trans hdb
  let C := neutralCost d r (Fintype.card L)*b^2
  let η := min 1 (min ((1-d)/b) ((b-1)/b))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hl) hb')
    (div_pos (sub_pos.mpr hb) hb'))
  have hbd (c : ℝ) (hc : 0 < c) (hc' : c ≤ η) : |R g| ≤ C*c := by
    have h₁ : c ≤ 1 := hc'.trans (min_le_left _ _)
    have h₂ : c*b ≤ 1-d := by
      rw [← le_div_iff₀ hb']
      exact hc'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ : c*b ≤ b-1 := by
      rw [← le_div_iff₀ hb']
      exact hc'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hn : nearOne (c*b) (bent g c) := by
      intro a
      unfold bent
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [abs_le]
      constructor <;> linarith only [(hg a).1,(hg a).2,hd,hl,hb]
    have hg₂ : Box d b (bent g c) := near_box (by linarith only [h₂]) (by linarith only [h₃]) hn
    have hq : |R (bent g c)| ≤ C*c^2 := by
      apply le_of_tendsto (read_point hR hg₂).abs
      refine Eventually.of_forall fun i => ?_
      have hh := quadratic_probe hd hdb.le hr.le (S.hat hd b r i) (δ := c*b) (by positivity)
        (by linarith only [h₂]) (by linarith only [h₃]) hn
      rw [lam_probe hd hg₂] at hh
      apply hh.trans
      have hC : 0 ≤ neutralCost d r (Fintype.card L)*(c*b)^2 := by
        unfold neutralCost
        positivity
      apply (mul_le_of_le_one_right hC (h.hat_radius hdb.le hr.le i)).trans_eq
      unfold C
      ring
    rw [h.read_affine hR hR' ht hl hb hr hs hw hz hz' hB hg ⟨hc.le,h₁⟩,abs_mul,abs_of_pos hc] at hq
    apply le_of_mul_le_mul_left _ hc
    apply hq.trans_eq
    ring
  have hlim : Tendsto (fun c : ℝ => C*c) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun c : ℝ => C*c) (𝓝 0) (𝓝 (C*0)) :=
      (continuous_const.mul continuous_id).continuousAt
    rw [mul_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hle : |R g| ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT hη] with c hc
    exact hbd c hc.1 hc.2
  exact abs_nonpos_iff.mp hle
end

/-- The main contradiction. -/
theorem Close.false (h : Close S U hd b r t ξ e) (ht : 0 < t) (hl : d < 1) (hb : 1 < b)
    (hr : 1 < r) (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {z : Msg L}
    (hz : z ∈ ξ.val.toMeasure.support) (hz' : Interior z) (hB : Bounded M t ξ.val) : False := by
  classical
  have hdb := hl.trans hb
  obtain ⟨R,hR,hR'⟩ := h.read_limit hdb.le hr.le hs
  obtain ⟨F,C,hF,hC,hc⟩ := compression.{0} M hd hdb hr hw (2*t)
  have h₁ : Tendsto (fun i => ∑ g ∈ F, |S.hat hd b r i (lam g)|) U (𝓝 0) := by
    have hh := tendsto_finsetSum F fun g hg => by
      have hq := (read_point hR (hF g hg)).abs
      rw [h.read_zero hR hR' ht hl hb hr hs hw hz hz' hB (hF g hg),abs_zero] at hq
      exact hq
    rwa [Finset.sum_const_zero] at hh
  have h₂ := (h₁.const_mul C).add ((h.rightErr.add h.leftErr).const_mul 4)
  simp only [mul_zero,add_zero] at h₂
  have h₃ : ∀ᶠ i in (U : Filter ι), (1:ℝ) ≤ C*(∑ g ∈ F, |S.hat hd b r i (lam g)|)+
      4*(S.right hd b r i/S.dist hd b r i+S.left hd b r i/S.dist hd b r i) := by
    filter_upwards [h.time_bound ht] with i hi
    have hp := h.pos i
    have hq := hc (S.τ i) (S.pos i).le hi.2 (S.W i) (S.y i).val (S.x i).val
    have hk : Kills (S.diff i) := kills_gap M (S.y i).property (S.x i).property
    have he : signal hd F (S.diff i) =
        S.dist hd b r i*∑ g ∈ F, |S.hat hd b r i (lam g)| := by
      have h₀ : ∑ a, |S.diff i (position a)| = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hk a,abs_zero]
      rw [signal,h₀,zero_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [lam_probe hd (hF g hg)]
      change _ = S.dist hd b r i*|(S.dist hd b r i)⁻¹*S.diff i (lam g)|
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp),← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    change S.dist hd b r i ≤ C*signal hd F (S.diff i)+
      4*(S.right hd b r i+S.left hd b r i) at hq
    rw [he] at hq
    have hx := div_le_div_of_nonneg_right hq hp.le
    rw [div_self hp.ne'] at hx
    apply hx.trans_eq
    field_simp
  have h₄ := ge_of_tendsto h₂ h₃
  norm_num at h₄

end Rate
end Visibility

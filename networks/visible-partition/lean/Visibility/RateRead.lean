module
public import Visibility.RateSupport

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Limits of the normalized entropy readouts, uniformly over all weights, and the
exact recursion satisfied by the limits of the path differences.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Leaf Ordered Walk
universe u
variable {L : Type u} [Fintype L] {M : SBM L} {d b r t : ℝ} {D : Dual L} {m : ℕ}

def rowTable (g : L → ℝ) (i : L) (_ : L) := g i

theorem row_table_pair (D : Dual L) (g : L → ℝ) (v : Msg L) :
    pair D (action (pointLaw v)) (tableEntropy (rowTable g)) = D (lam g) := by
  rw [pair_point]
  congr 1
  ext u
  change Λ (∑ i, u.val i*∑ j, g i*v.val j) = Λ (∑ i, g i*u.val i)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,v.property.2,mul_one,mul_comm]

theorem row_rate (hd : 0 < d) (hb : d ≤ b) (hs : pathRate d b r < 1) : decay d b r < 1 := by
  apply lt_of_le_of_lt _ hs
  have hb' := hd.trans_le hb
  unfold pathRate decay
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  apply sub_le_sub_left
  have hx : 0 ≤ d/b := by positivity
  have hx' : d/b ≤ 1 := (div_le_one hb').mpr hb
  have he : (d/b)^2/(b/d)^2 = (d/b)^4 := by field_simp
  rw [he]
  calc
    _ ≤ (d/b)^1 := pow_le_pow_of_le_one hx hx' (by norm_num)
    _ = d/b := pow_one _

def readCost (d b r : ℝ) := tableCost d b r*(1/d*(b/d))

theorem read_bound (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) {g : L → ℝ} (hg : Box d b g) [Nonempty L] :
    |D (lam g)| ≤ readCost d b r*radius D hd b r := by
  obtain ⟨a⟩ := ‹Nonempty L›
  have h := table_bound (E := action (pointLaw (vertex a))) hk hd hb hr hd hb (row_rate hd hb hs)
    (A := rowTable g) (fun i _ => hg i)
  rw [row_table_pair] at h
  apply h.trans
  have hb' := hd.trans_le hb
  have hc : 0 ≤ tableCost d b r := by
    have := sub_pos.mpr (row_rate hd hb hs)
    unfold tableCost
    positivity
  have hn := radius_nonneg D hd hb hr
  have hp := point_radius hd hb hr (vertex a)
  calc
    _ ≤ tableCost d b r*(radius D hd b r/d*(b/d)) := by gcongr
    _ = _ := by unfold readCost;ring

theorem slice_send (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (p : Children L m) (v : Msg L) :
    D (slice (pathEntropy M p) v) = weight M p v*D (lam (columnMean M (send M p v))) := by
  apply kills_scale hk (weight_pos M p v) (base_pos hd (column_box M hw _))
  intro u
  change Λ (weight M p v*M.link u (send M p v)) = _
  rw [column_link,M.link_comm]

theorem defect_send (hk : Kills D) (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (p : Children L m) (v : Msg L) :
    D (defect M p v) =
      (∑ a, v.val a*(weight M p (vertex a)*D (lam (columnMean M (send M p (vertex a))))))-
        weight M p v*D (lam (columnMean M (send M p v))) := by
  rw [defect,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,slice_send hk hd hw]

/-- Adding a letter to the path is an exact operation on the Jensen differences. -/
theorem defect_step (p : Children L m) (v w : Msg L) :
    (childAction M (defect M p v)).curry w = defect M (prepend w p) v := by
  ext u
  have hl := M.link_pos w u
  have h (x : Msg L) : Λ (value M (prepend w p) u x) =
      M.link w u*Λ (value M p (attach M w u) x)+
        M.link w u*log (M.link w u)*value M p (attach M w u) x+(1-M.link w u) := by
    rw [value_prepend]
    exact lam_scale hl (value_pos M _ _ _)
  have hm : ∑ a, v.val a*value M p (attach M w u) (vertex a) = value M p (attach M w u) v :=
    column_mix M p _ v
  have e (q : ℕ) (p : Children L q) (x : Msg L) : defect M p v x =
      (∑ a, v.val a*Λ (value M p x (vertex a)))-Λ (value M p x v) := by
    rw [defect,ContinuousMap.sub_apply,ContinuousMap.sum_apply]
    rfl
  change M.link w u*defect M p v (attach M w u) = defect M (prepend w p) v u
  rw [e,e]
  simp only [h,mul_add,Finset.sum_add_distrib]
  have h₁ : ∑ a, v.val a*(M.link w u*Λ (value M p (attach M w u) (vertex a))) =
      M.link w u*∑ a, v.val a*Λ (value M p (attach M w u) (vertex a)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  have h₂ : ∑ a, v.val a*(M.link w u*log (M.link w u)*value M p (attach M w u) (vertex a)) =
      M.link w u*log (M.link w u)*value M p (attach M w u) v := by
    rw [← hm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [h₁,h₂,← Finset.sum_mul,v.property.2]
  ring

/-! One step of the operator between the two laws. -/

section
variable {ι : Type*} (S : Data M ι)

def Data.op (i : ι) : M.Domain → M.Domain := (S.W i).operator M (S.pos i).le

theorem Data.op_cont (i : ι) : Continuous (S.op i) := (S.W i).operator_cont M (S.pos i).le

def Data.flow (i : ι) : Law L := meanLaw M (S.op_cont i) (S.x i) (S.y i)

theorem Data.flow_eq (i : ι) (f : C(Msg L,ℝ)) :
    S.diff i f = S.τ i*Star.eval (childDiff M (S.x i).val (S.y i).val f) (S.flow i)+
      (errorMap M (S.W i) (S.pos i).le (S.y i).val f-
        errorMap M (S.W i) (S.pos i).le (S.x i).val f) := by
  have h := (finite_rule M (S.W i) (S.pos i).le).child (S.x i) (S.y i) f
  rw [error_gap M (S.W i) (S.pos i).le (S.x i).property,
    error_gap M (S.W i) (S.pos i).le (S.y i).property]
  unfold Data.flow
  rw [mean_law_eval]
  change _ = S.τ i*integralTest M ((S.W i).operator M (S.pos i).le) (S.x i) (S.y i)
    (childDiff M (S.x i).val (S.y i).val f)+_
  rw [← h]
  simp only [Data.diff,gap_eval]
  change _ = (∫ u, f u ∂((S.W i).update M (S.pos i).le (S.y i).property).toMeasure)-
    (∫ u, f u ∂((S.W i).update M (S.pos i).le (S.x i).property).toMeasure)+_
  ring
end

variable {ι : Type*} {S : Data M ι} {U : Ultrafilter ι} {hd : 0 < d}
  {ξ : M.Domain} {e : ι → ℝ}

theorem Close.flow_tendsto (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) : Tendsto S.flow U (𝓝 ξ.val) := by
  apply weak_pair hd hb.le hr _ (h.image_tendsto hb.le hr)
  have hs := (h.dist_zero hb.le hr).const_mul (exp (2*t*2*b))
  rw [mul_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ => radius_nonneg _ hd hb.le hr.le) ?_ hs
  filter_upwards [h.time_bound ht] with i hi
  apply mean_near hd hb hr
  intro s
  let x := onLine M (S.x i) (S.y i) s
  have hx := update_lip M (S.W i) hd hb.le hr.le hw (S.pos i).le x.val (S.x i).val
  have he : ReplicaMetric.response M (S.W i) (S.pos i).le x.val (S.x i).val =
      gap (trace M (S.op i) (S.x i) (S.y i) s) (S.image i).val := by
    unfold ReplicaMetric.response ReplicaMetric.update
    rw [error_gap M (S.W i) (S.pos i).le x.property,
      error_gap M (S.W i) (S.pos i).le (S.x i).property]
    unfold gap
    rw [sub_sub_cancel,sub_sub_cancel]
    rfl
  rw [he] at hx
  apply hx.trans
  have hb' := hd.trans hb
  have h₁ : exp (S.τ i*2*b) ≤ exp (2*t*2*b) := by
    apply exp_le_exp.mpr
    have := hi.2
    gcongr
  exact mul_le_mul h₁ (chord_near hd hb.le hr.le _ _ s) (radius_nonneg _ hd hb.le hr.le)
    (exp_pos _).le

/-- A uniform limit for the normalized readouts. -/
theorem Close.read_limit (h : Close S U hd b r t ξ e) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) :
    ∃ R : (L → ℝ) → ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), ∀ g, Box d b g →
      |S.hat hd b r i (lam g)-R g| ≤ ε) ∧
      ∀ {X : Type u} [TopologicalSpace X] {g : X → L → ℝ}, (∀ a, Continuous fun x => g x a) →
        (∀ x, Box d b (g x)) → Continuous fun x => R (g x) := by
  obtain ⟨f,hf⟩ := h.moment_limit hb hr
  let E := action (pointLaw M.centre)
  have hq := row_rate hd hb hs
  have h₁ (i : ι) : Tame (1/d) r (moments (S.hat hd b r i)) := fun k =>
    (moments_tame (S.hat hd b r i) hd hb hr k).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.hat_radius hb hr i) hd.le)
        (pow_nonneg (zero_le_one.trans hr) k))
  have h₂ : Tame (radius E hd b r/d) r (moments E) := moments_tame E hd hb hr
  have h₃ := tame_limit h₁ hf
  refine ⟨fun g => tableValue (rowTable g) b f (moments E),?_,?_⟩
  · intro ε hε
    filter_upwards [table_uniform (l := (U : Filter ι)) hd hb hq h₁ (fun _ : ι => h₂) h₃ h₂ hf
      (fun _ _ => tendsto_const_nhds) hε] with i hi g hg
    have hh := hi (rowTable g) (fun i _ => hg i)
    rwa [← table_eq (A := rowTable g) (E := E) (S.hat_kills hd b r i) hd hb (fun i _ => hg i),
      row_table_pair] at hh
  · intro X _ g hg hb'
    exact table_continuous (A := fun x => rowTable (g x)) (fun i _ => hg i) hd hb hq
      (fun x i _ => hb' x i) h₃ h₂

/-- The limit of the Jensen differences of a path. -/
def shape (M : SBM L) (R : (L → ℝ) → ℝ) (v : Msg L) (p : Children L m) :=
  (∑ a, v.val a*(weight M p (vertex a)*R (columnMean M (send M p (vertex a)))))-
    weight M p v*R (columnMean M (send M p v))

section
variable {R : (L → ℝ) → ℝ}
  (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι), ∀ g, Box d b g →
    |S.hat hd b r i (lam g)-R g| ≤ ε)
  (hR' : ∀ {X : Type u} [TopologicalSpace X] {g : X → L → ℝ}, (∀ a, Continuous fun x => g x a) →
    (∀ x, Box d b (g x)) → Continuous fun x => R (g x))

include hR' in
theorem shape_cont (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (v : Msg L) :
    Continuous (shape M R v (m := m)) := by
  have h (x : Msg L) : Continuous fun p : Children L m =>
      weight M p x*R (columnMean M (send M p x)) := by
    have hs : Continuous fun p : Children L m => send M p x :=
      (send_cont M).comp (continuous_id.prodMk continuous_const)
    exact ((weight_cont M).comp (continuous_id.prodMk continuous_const)).mul
      (hR' (fun a => (M.field_cont a).comp hs) fun p => column_box M hw _)
  exact (continuous_finsetSum _ fun a _ => continuous_const.mul (h _)).sub (h v)

include hR in
theorem Close.shape_limit (_h : Close S U hd b r t ξ e) (hb : d ≤ b)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), ∀ (v : Msg L) (p : Children L m),
      |S.hat hd b r i (defect M p v)-shape M R v p| ≤ ε := by
  have hb' := hd.trans_le hb
  have hc : 0 < 2*b^m := by positivity
  filter_upwards [hR (ε/(2*b^m)) (div_pos hε hc)] with i hi v p
  have hk := S.hat_kills hd b r i
  have hq (x : Msg L) : |weight M p x*S.hat hd b r i (lam (columnMean M (send M p x)))-
      weight M p x*R (columnMean M (send M p x))| ≤ b^m*(ε/(2*b^m)) := by
    rw [← mul_sub,abs_mul,abs_of_pos (weight_pos M p x)]
    exact mul_le_mul (weight_le M (fun i j => (hw i j).2) p x) (hi _ (column_box M hw _))
      (abs_nonneg _) (by positivity)
  rw [defect_send hk hd hw,shape,sub_sub_sub_comm,← Finset.sum_sub_distrib]
  have h₁ : |∑ a, (v.val a*(weight M p (vertex a)*
      S.hat hd b r i (lam (columnMean M (send M p (vertex a)))))-
        v.val a*(weight M p (vertex a)*R (columnMean M (send M p (vertex a)))))| ≤
      b^m*(ε/(2*b^m)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hx (a : L) : |v.val a*(weight M p (vertex a)*
        S.hat hd b r i (lam (columnMean M (send M p (vertex a)))))-
          v.val a*(weight M p (vertex a)*R (columnMean M (send M p (vertex a))))| ≤
        v.val a*(b^m*(ε/(2*b^m))) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (v.property.1 a)]
      exact mul_le_mul_of_nonneg_left (hq _) (v.property.1 a)
    apply (Finset.sum_le_sum fun a _ => hx a).trans_eq
    rw [← Finset.sum_mul,v.property.2,one_mul]
  apply (abs_sub _ _).trans ((add_le_add h₁ (hq v)).trans_eq _)
  field_simp
  ring

theorem Close.hat_eq (h : Close S U hd b r t ξ e) (i : ι) (f : C(Msg L,ℝ)) :
    S.hat hd b r i f = S.τ i*(∫ w, S.hat hd b r i ((childAction M f).curry w)
      ∂(S.flow i).toMeasure)+
        (errorMap M (S.W i) (S.pos i).le (S.y i).val f/S.dist hd b r i-
          errorMap M (S.W i) (S.pos i).le (S.x i).val f/S.dist hd b r i) := by
  have hp := (h.pos i).ne'
  have he : ∫ w, S.hat hd b r i ((childAction M f).curry w) ∂(S.flow i).toMeasure =
      (S.dist hd b r i)⁻¹*Star.eval (childDiff M (S.x i).val (S.y i).val f) (S.flow i) := by
    change _ = (S.dist hd b r i)⁻¹*∫ w, childDiff M (S.x i).val (S.y i).val f w
      ∂(S.flow i).toMeasure
    rw [← integral_const_mul]
    rfl
  rw [he]
  change (S.dist hd b r i)⁻¹*S.diff i f = _
  rw [S.flow_eq i f]
  field_simp

include hR hR' in
/-- The limits satisfy the recursion exactly. -/
theorem Close.shape_step (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (v : Msg L)
    (p : Children L m) :
    shape M R v p = t*∫ w, shape M R v (prepend w p) ∂ξ.val.toMeasure := by
  have hb' := hd.trans hb
  have h₁ : Tendsto (fun i => S.hat hd b r i (defect M p v)) U (𝓝 (shape M R v p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.shape_limit hR hb.le hw (m := m) (half_pos hε)] with i hi
    rw [Real.dist_eq]
    exact (hi v p).trans_lt (half_lt_self hε)
  have hpre : Continuous fun w : Msg L => prepend w p :=
    prepend_cont.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous fun w => shape M R v (prepend w p) := (shape_cont hR' hw v).comp hpre
  have h₂ : Tendsto (fun i => ∫ w, S.hat hd b r i (defect M (prepend w p) v)
      ∂(S.flow i).toMeasure) U (𝓝 (∫ w, shape M R v (prepend w p) ∂ξ.val.toMeasure)) := by
    apply uniform_mean _ hc
    · intro ε hε
      filter_upwards [h.shape_limit hR hb.le hw (m := m+1) hε] with i hi w
      exact hi v (prepend w p)
    · exact (law_cont hc).continuousAt.tendsto.comp (h.flow_tendsto ht hb hr hw)
    · intro i
      have hx : (fun w => S.hat hd b r i (defect M (prepend w p) v)) =
          fun w => S.hat hd b r i ((childAction M (defect M p v)).curry w) :=
        funext fun w => by rw [defect_step]
      rw [hx]
      exact (S.hat hd b r i).continuous.comp (childAction M (defect M p v)).curry.continuous
  have h₃ {x : ι → M.Domain} (hx : Tendsto (fun i => radius (errorMap M (S.W i) (S.pos i).le
      (x i).val) hd b r/S.dist hd b r i) U (𝓝 0)) :
      Tendsto (fun i => errorMap M (S.W i) (S.pos i).le (x i).val (defect M p v)/
        S.dist hd b r i) U (𝓝 0) := by
    let C := 2*(b^(m+1)*(pathCost d b r*(1/d*(b/d))))
    have hh := hx.const_mul C
    rw [mul_zero] at hh
    apply squeeze_zero_norm _ hh
    intro i
    have hp := h.pos i
    have hk : Kills (errorMap M (S.W i) (S.pos i).le (x i).val) := by
      rw [error_gap M (S.W i) (S.pos i).le (x i).property]
      exact kills_gap M (x i).property ((S.W i).update_prior M (S.pos i).le (x i).property)
    let ρ := radius (errorMap M (S.W i) (S.pos i).le (x i).val) hd b r
    let B := b^(m+1)*(pathCost d b r*(ρ/d*(b/d)))
    have hB (x' : Msg L) := slice_bound M hk hd hb.le hr.le hs hw p x'
    have hD : |errorMap M (S.W i) (S.pos i).le (x i).val (defect M p v)| ≤ 2*B := by
      rw [defect,map_sub,map_sum]
      apply (abs_sub _ _).trans
      have hz : |∑ a, errorMap M (S.W i) (S.pos i).le (x i).val
          (v.val a • slice (pathEntropy M p) (vertex a))| ≤ B := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        have hy (a : L) : |errorMap M (S.W i) (S.pos i).le (x i).val
            (v.val a • slice (pathEntropy M p) (vertex a))| ≤ v.val a*B := by
          rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (v.property.1 a)]
          exact mul_le_mul_of_nonneg_left (hB _) (v.property.1 a)
        apply (Finset.sum_le_sum fun a _ => hy a).trans_eq
        rw [← Finset.sum_mul,v.property.2,one_mul]
      have hy := hB v
      linarith only [hz,hy]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
    apply (div_le_div_of_nonneg_right hD hp.le).trans_eq
    unfold C B ρ
    ring
  have h₄ := (h.time.mul h₂).add ((h₃ h.rightErr).sub (h₃ h.leftErr))
  rw [sub_zero,add_zero] at h₄
  apply tendsto_nhds_unique h₁
  refine h₄.congr fun i => ?_
  rw [h.hat_eq i (defect M p v)]
  simp only [defect_step]

include hR hR' in
theorem Close.shape_iterate (h : Close S U hd b r t ξ e) (ht : 0 < t) (hb : d < b) (hr : 1 < r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (v : Msg L) (m : ℕ) :
    shape M R v (Fin.elim0 : Children L 0) =
      t^m*∫ p, shape M R v p ∂draws ξ.val m := by
  induction m with
  | zero =>
    have he : ∫ p, shape M R v p ∂draws ξ.val 0 = shape M R v (Fin.elim0 : Children L 0) := by
      have hx (p : Children L 0) : shape M R v p = shape M R v (Fin.elim0 : Children L 0) :=
        congrArg (shape M R v) (Subsingleton.elim _ _)
      simp only [hx,integral_const,probReal_univ,one_smul]
    rw [he,pow_zero,one_mul]
  | succ m ih =>
    rw [ih,draws_eval ξ.val (shape_cont hR' hw v),pow_succ,mul_assoc]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p =>
      h.shape_step hR hR' ht hb hr hs hw v p)
end

end Rate
end Visibility

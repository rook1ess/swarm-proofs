module
public import Visibility.RateEnergy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Geometric decay of the iterates below the density at which the second minors of
the paths have bounded moments. Quadratic functions decay; linear functions
approach functions with constant coefficients.
-/
namespace Inside
open MeasureTheory SBM Leaf Walk Visibility.Star ReplicaMetric
universe u v
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] {M : SBM L}
  {π : Grouping L C} {d b ρ K T : ℝ} {k : ℕ}

theorem path_vector (w : Children L (k+1)) (v : Msg L) (i : L) :
    Walk.weight M w v*(send M w v).val i = (w 0).val i*value M (drop w) (vertex i) v := by
  change Walk.weight M (drop w) v*M.link (w 0) (send M (drop w) v)*
    (attach M (w 0) (send M (drop w) v)).val i = _
  rw [mul_assoc,link_val,value_field]
  ring

theorem path_weight (w : Children L (k+1)) (v : Msg L) :
    Walk.weight M w v = value M (drop w) (w 0) v := rfl

/-- The lower bound of the weight of a path. -/
def base (M : SBM L) (d b : ℝ) (w : Children L (k+1)) : ℝ := share L d b*Walk.total M (drop w)

theorem base_pos (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (w : Children L (k+1)) :
    0 < base M d b w := by
  obtain ⟨c,-⟩ := SBM.some_pos (w 0)
  have : Nonempty L := ⟨c⟩
  have hb : 0 < b := hd.trans_le ((hw c c).1.trans (hw c c).2)
  exact mul_pos (share_pos hd hb) (total_pos M _)

theorem base_le (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (w : Children L (k+1))
    (v : Msg L) : base M d b w ≤ Walk.weight M w v := value_floor hd hw (drop w) (w 0) v

/-- The hidden part after a path. -/
theorem path_hidden (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    {w : Children L (k+1)} (hc : ∀ i, blur M π (w i) = w i) (v : Msg L) :
    ∑ c, |hide M π (fun i => (w 0).val i*value M (drop w) (vertex i) v) c| ≤
      rough M π v*(minors M (drop w)/base M d b w) := by
  have hB := base_pos hd hw w
  have h (c : L) : |hide M π (fun i => (w 0).val i*value M (drop w) (vertex i) v) c| ≤
      (w 0).val c*(rough M π v*(minors M (drop w)/base M d b w)) := by
    apply hide_class (hc 0)
    intro i hi
    rw [← mul_div_assoc,le_div_iff₀ hB]
    exact row_gap he hd hw (fun j => hc j.succ) v hi
  apply (Finset.sum_le_sum fun c _ => h c).trans_eq
  rw [← Finset.sum_mul,(w 0).property.2,one_mul]

theorem path_rough (w : Children L (k+1)) (v : Msg L) :
    Walk.weight M w v*rough M π (send M w v) =
      ∑ c, |hide M π (fun i => (w 0).val i*value M (drop w) (vertex i) v) c| := by
  rw [← hide_rough,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hs : Walk.weight M w v * |hide M π (send M w v).val c| =
      |Walk.weight M w v*hide M π (send M w v).val c| := by
    rw [abs_mul,abs_of_pos (weight_pos M w v)]
  rw [hs,← hide_smul]
  congr 2
  funext i
  exact path_vector w v i

/-- A quadratic function after a path. -/
theorem path_quad (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {φ : L → L → C(Msg L,ℝ)} (h : ∀ a e, Soft K (φ a e))
    {w : Children L (k+1)} (hc : ∀ i, blur M π (w i) = w i) (v : Msg L) :
    |Walk.weight M w v*quad M π φ (send M w v)| ≤
      K*rough M π v^2*(minors M (drop w)^2/base M d b w^3) := by
  have hB := base_pos hd hw w
  have hW := base_le hd hw w v
  have hW₀ := weight_pos M w v
  have hr := path_hidden he hd hw hc v
  rw [← path_rough] at hr
  have hr₀ : 0 ≤ Walk.weight M w v*rough M π (send M w v) :=
    mul_nonneg hW₀.le (rough_nonneg M π _)
  rw [abs_mul,abs_of_pos hW₀]
  calc
    _ ≤ Walk.weight M w v*(K*rough M π (send M w v)^2) :=
      mul_le_mul_of_nonneg_left (quad_abs hK h _) hW₀.le
    _ = K*((Walk.weight M w v*rough M π (send M w v))^2/Walk.weight M w v) := by
      field_simp
    _ ≤ K*((rough M π v*(minors M (drop w)/base M d b w))^2/base M d b w) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hr₀ hr 2) hB hW) hK
    _ = _ := by
      field_simp

/-- Two messages are close after a path. -/
theorem path_near (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (w : Children L (k+1))
    (v u : Msg L) : distance₁ (send M w v) (send M w u) ≤
      minors M (drop w)/base M d b w^2 := by
  let p := drop w
  let x := w 0
  have hB := base_pos hd hw w
  have hW := base_le hd hw w v
  have hW' := base_le hd hw w u
  have hv := weight_pos M w v
  have hu := weight_pos M w u
  have hg := minors_nonneg (M := M) p
  have hsum (v : Msg L) : Walk.weight M w v = ∑ i, x.val i*value M p (vertex i) v := by
    have h : ∑ i, Walk.weight M w v*(send M w v).val i = Walk.weight M w v := by
      rw [← Finset.mul_sum,(send M w v).property.2,mul_one]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => path_vector w v i
  have h (c : L) : |(send M w v).val c-(send M w u).val c| ≤
      x.val c*(minors M p/base M d b w^2) := by
    have h₁ : (send M w v).val c-(send M w u).val c =
        x.val c*(value M p (vertex c) v*Walk.weight M w u-
          value M p (vertex c) u*Walk.weight M w v)/(Walk.weight M w v*Walk.weight M w u) := by
      rw [eq_div_iff (mul_pos hv hu).ne']
      have h₂ := path_vector (M := M) w v c
      have h₃ := path_vector (M := M) w u c
      calc
        _ = Walk.weight M w v*(send M w v).val c*Walk.weight M w u-
            Walk.weight M w u*(send M w u).val c*Walk.weight M w v := by ring
        _ = _ := by
          rw [h₂,h₃]
          ring
    have h₂ : |value M p (vertex c) v*Walk.weight M w u-
        value M p (vertex c) u*Walk.weight M w v| ≤ minors M p := by
      rw [hsum v,hsum u]
      have h₃ : value M p (vertex c) v*(∑ i, x.val i*value M p (vertex i) u)-
          value M p (vertex c) u*(∑ i, x.val i*value M p (vertex i) v) =
          ∑ i, x.val i*(value M p (vertex c) v*value M p (vertex i) u-
            value M p (vertex i) v*value M p (vertex c) u) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h₄ (i : L) : |value M p (vertex c) v*value M p (vertex i) u-
          value M p (vertex i) v*value M p (vertex c) u| ≤ minors M p := by
        have h₅ := minor_bound (M := M) p (msg_abs v).le (msg_abs u).le c i
        rw [← minor_expand,mul_one,one_mul] at h₅
        rw [value_sum p (vertex c) v,value_sum p (vertex i) u,value_sum p (vertex i) v,
          value_sum p (vertex c) u]
        exact h₅
      rw [h₃]
      exact (one_sum (msg_abs x).le h₄ hg).trans_eq (one_mul _)
    rw [h₁,abs_div,abs_mul,abs_of_nonneg (x.property.1 c),abs_of_pos (mul_pos hv hu),
      ← mul_div_assoc]
    apply div_le_div₀ (mul_nonneg (x.property.1 c) hg)
      (mul_le_mul_of_nonneg_left h₂ (x.property.1 c)) (by positivity)
    rw [sq]
    exact mul_le_mul hW hW' hB.le hv.le
  apply (Finset.sum_le_sum fun c _ => h c).trans_eq
  rw [← Finset.sum_mul,x.property.2,one_mul]

/-- The constant coefficients that a linear function approaches along a path. -/
def pathCoef (M : SBM L) (π : Grouping L C) (ψ : L → C(Msg L,ℝ)) (w : Children L k) (a : L) : ℝ :=
  ∑ c, (Walk.weight M w (vertex a)*hide M π (send M w (vertex a)).val c)*ψ c (send M w M.centre)

theorem pathCoef_cont (ψ : L → C(Msg L,ℝ)) (a : L) :
    Continuous fun w : Children L k => pathCoef M π ψ w a := by
  have hp (v : Msg L) : Continuous fun w : Children L k => ((w,v) : Children L k × Msg L) :=
    continuous_id.prodMk continuous_const
  have h₁ (v : Msg L) : Continuous fun w : Children L k => send M w v :=
    (send_cont M).comp (hp v)
  have h₂ (v : Msg L) : Continuous fun w : Children L k => Walk.weight M w v :=
    (weight_cont M).comp (hp v)
  exact continuous_finsetSum _ fun c _ => ((h₂ _).mul
    ((hide_cont (M := M) (π := π) c).comp (h₁ _))).mul ((ψ c).continuous.comp (h₁ _))

theorem path_lin (he : M.Equitable π) (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hK : 0 ≤ K) {ψ : L → C(Msg L,ℝ)} (h : ∀ a, Soft K (ψ a))
    {w : Children L (k+1)} (hc : ∀ i, blur M π (w i) = w i) (v : Msg L) :
    |Walk.weight M w v*lin M π ψ (send M w v)-∑ a, hide M π v.val a*pathCoef M π ψ w a| ≤
      K*rough M π v*(minors M (drop w)^2/base M d b w^3) := by
  let p := drop w
  let x := w 0
  let y := fun (v : Msg L) (i : L) => x.val i*value M p (vertex i) v
  let s₀ := send M w M.centre
  have hB := base_pos hd hw w
  have hg := minors_nonneg (M := M) p
  have hy (v : Msg L) (c : L) : Walk.weight M w v*hide M π (send M w v).val c =
      hide M π (y v) c := by
    rw [← hide_smul]
    congr 1
    funext i
    exact path_vector w v i
  have h₁ : Walk.weight M w v*lin M π ψ (send M w v) = ∑ c, hide M π (y v) c*ψ c (send M w v) := by
    rw [lin_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [← mul_assoc,hy]
  have hq (c : L) : hide M π (y (blur M π v)) c = 0 := by
    rw [← hy,hide_msg,send_class he hc (blur_blur M π v),sub_self,mul_zero]
  have h₂ (c : L) : hide M π (y v) c = ∑ a, hide M π v.val a*hide M π (y (vertex a)) c := by
    have h₆ : hide M π (y v) c = hide M π (y v) c-hide M π (y (blur M π v)) c := by
      rw [hq c,sub_zero]
    rw [h₆,← hide_sub]
    simp only [← hide_smul]
    rw [← hide_sum]
    congr 1
    funext i
    unfold y
    rw [← mul_sub,value_sum p (vertex i) v,value_sum p (vertex i) (blur M π v),
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hide_msg]
    ring
  have h₃ : ∑ a, hide M π v.val a*pathCoef M π ψ w a = ∑ c, hide M π (y v) c*ψ c s₀ := by
    unfold pathCoef
    simp only [hy,h₂,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
      unfold s₀
      ring
  rw [h₁,h₃,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have h₄ := path_near (M := M) hd hw w v M.centre
  have h₅ := one_sum (path_hidden he hd hw hc v) (fun c => ((h c).2 (send M w v) s₀).trans
    (mul_le_mul_of_nonneg_left h₄ hK)) (by positivity)
  apply h₅.trans_eq
  field_simp

end Inside
end Visibility

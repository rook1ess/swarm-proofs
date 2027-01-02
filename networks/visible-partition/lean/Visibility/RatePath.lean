module
public import Visibility.RateForm
public import Visibility.PathStability

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Entropy of a bilinear path in the recursion. After division by its central
value a path matrix has entries between two constants that do not depend on
its length, so the estimates for tables apply uniformly.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Walk Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {d b r R : ℝ} {D E : Dual L} {k : ℕ}

def pathEntropy (q : Children L k) : PairTest L :=
  ⟨fun z => Λ (value M q z.1 z.2),by
    have h : Continuous fun z : Msg L × Msg L => value M q z.1 z.2 :=
      value_cont M continuous_const continuous_fst continuous_snd
    exact ((continuous_mul_log.comp h).sub h).add continuous_const⟩

def size (q : Children L k) := value M q M.centre M.centre

theorem size_pos (q : Children L k) : 0 < size M q := value_pos M _ _ _

theorem size_cont : Continuous (size M (k := k)) := value_path M _ _

theorem weight_le (hb : ∀ i j, M.kernel i j ≤ b) (q : Children L k) (v : Msg L) :
    weight M q v ≤ b^k := by
  have hl (u v : Msg L) : M.link u v ≤ b := by
    rw [← column_link M u v]
    have h : ∀ i, columnMean M u i ≤ b := fun i => by
      have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        mul_le_mul_of_nonneg_right (hb i j) (u.property.1 j)
      rw [← Finset.mul_sum,u.property.2,mul_one] at hh
      exact hh
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (h j) (v.property.1 j)
    rw [← Finset.mul_sum,v.property.2,mul_one] at hh
    exact hh
  induction k with
  | zero => simp [Walk.weight]
  | succ k ih =>
    rw [Walk.weight,pow_succ]
    exact mul_le_mul (ih _) (hl _ _) (M.link_pos _ _).le
      ((weight_pos M (drop q) v).le.trans (ih _))

theorem value_le (_hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (q : Children L k)
    (u v : Msg L) : value M q u v ≤ b^(k+1) := by
  have hl : M.link u (send M q v) ≤ b := by
    rw [← column_link M u]
    exact (range_mean (column_box M hw u) _).2
  rw [value,pow_succ]
  exact mul_le_mul (weight_le M (fun i j => (hw i j).2) q v) hl (M.link_pos _ _).le
    ((weight_pos M q v).le.trans (weight_le M (fun i j => (hw i j).2) q v))

def ratioTable (q : Children L k) (i j : L) :=
  value M q (vertex i) (vertex j)/size M q

theorem table_range (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (q : Children L k) (i j : L) :
    ratioTable M q i j ∈ Set.Icc ((d/b)^2) ((b/d)^2) := by
  obtain ⟨a,_⟩ := SBM.some_pos M.centre
  have hb := hd.trans_le ((hw a a).1.trans (hw a a).2)
  have hp := size_pos M q
  have hv := value_pos M q (vertex i) (vertex j)
  have hq : 0 < b/d := div_pos hb hd
  constructor
  · have h₁ := right_bound M hd hw q M.centre M.centre (vertex j)
    have h₂ := left_bound M hd hw q M.centre (vertex j) (vertex i)
    have h₃ : size M q ≤ (b/d)^2*value M q (vertex i) (vertex j) := by
      apply h₁.trans
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hq.le
    rw [ratioTable,le_div_iff₀ hp]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (d/b))
    have h₅ : (d/b)^2*((b/d)^2*value M q (vertex i) (vertex j)) =
        value M q (vertex i) (vertex j) := by field_simp
    rwa [h₅] at h₄
  · have h₁ := right_bound M hd hw q (vertex i) (vertex j) M.centre
    have h₂ := left_bound M hd hw q (vertex i) M.centre M.centre
    rw [ratioTable,div_le_iff₀ hp]
    apply h₁.trans
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hq.le

theorem value_form (q : Children L k) (u v : Msg L) :
    value M q u v = size M q*form (ratioTable M q) (u,v) := by
  have hp := (size_pos M q).ne'
  have he (i : L) : ∑ j, ratioTable M q i j*v.val j = value M q (vertex i) v/size M q := by
    rw [← column_mix M q (vertex i) v,Walk.mix,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by unfold ratioTable;ring
  change _ = size M q*∑ i, u.val i*∑ j, ratioTable M q i j*v.val j
  simp only [he]
  rw [← mix_row M q v u,Walk.mix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [row]
  field_simp

theorem lam_scale {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Λ (c*x) = c*Λ x+(c*log c)*x+(1-c) := by
  unfold Λ
  rw [log_mul hc.ne' hx.ne']
  ring

theorem path_table (q : Children L k) :
    pathEntropy M q = size M q • tableEntropy (ratioTable M q) +
      (size M q*log (size M q)) • form (ratioTable M q) + (1-size M q) • (1 : PairTest L) := by
  ext ⟨u,v⟩
  have hp := size_pos M q
  have hv : 0 < form (ratioTable M q) (u,v) := by
    have h := value_pos M q u v
    rw [value_form] at h
    exact pos_of_mul_pos_right h hp.le
  have he := lam_scale hp hv
  rw [← value_form] at he
  change Λ (value M q u v) = size M q*Λ (form (ratioTable M q) (u,v))+
    size M q*log (size M q)*form (ratioTable M q) (u,v)+(1-size M q)*1
  rw [he,mul_one]

theorem pair_path (hk : Kills D) (q : Children L k) :
    pair D E (pathEntropy M q) = size M q*pair D E (tableEntropy (ratioTable M q)) := by
  rw [path_table,map_add,map_add,map_smul,map_smul,map_smul,pair_form hk,pair_one hk]
  simp only [smul_eq_mul,mul_zero,add_zero]

/-- The admissible discounts of the norm for all paths simultaneously. -/
def pathRate (d b r : ℝ) := decay ((d/b)^2) ((b/d)^2) r

def pathCost (d b r : ℝ) := tableCost ((d/b)^2) ((b/d)^2) r

theorem ratio_order (hd : 0 < d) (hb : d ≤ b) : (d/b)^2 ≤ (b/d)^2 := by
  have hp := hd.trans_le hb
  exact pow_le_pow_left₀ (by positivity) (((div_le_one hp).mpr hb).trans
    ((one_le_div hd).mpr hb)) 2

theorem pathCost_nonneg (_hd : 0 < d) (_hb : d ≤ b) (hs : pathRate d b r < 1) :
    0 ≤ pathCost d b r := by
  have h := sub_pos.mpr hs
  unfold pathRate at h
  unfold pathCost tableCost
  positivity

theorem path_bound (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (q : Children L k) :
    |pair D E (pathEntropy M q)| ≤
      b^(k+1)*(pathCost d b r*(radius D hd b r/d*(radius E hd b r/d))) := by
  have hp := hd.trans_le hb
  have h := table_bound (E := E) hk hd hb hr (by positivity : 0 < (d/b)^2)
    (ratio_order hd hb) hs (table_range M hd hw q)
  rw [pair_path M hk,abs_mul,abs_of_pos (size_pos M q)]
  exact mul_le_mul (value_le M hd hw q _ _) h (abs_nonneg _) (by positivity)

variable {ι : Type*} {l : Filter ι} {f₀ g₀ : Moments L}

/-- Along a family with convergent moments the second-order functional of a
path converges uniformly over all paths of a given length. -/
theorem path_uniform [l.NeBot] {D E : ι → Dual L} (hk : ∀ i, Kills (D i))
    (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (hR : ∀ i, radius (D i) hd b r ≤ R) (hR' : ∀ i, radius (E i) hd b r ≤ R)
    (hl : ∀ k x, Tendsto (fun i => moments (D i) k x) l (𝓝 (f₀ k x)))
    (hl' : ∀ k x, Tendsto (fun i => moments (E i) k x) l (𝓝 (g₀ k x))) (k : ℕ) :
    ∃ Φ : Children L k → ℝ, Continuous Φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ q : Children L k,
      |pair (D i) (E i) (pathEntropy M q)-Φ q| ≤ ε := by
  have hp := hd.trans_le hb
  have hα : 0 < (d/b)^2 := by positivity
  have hab := ratio_order hd hb
  have ht (D : ι → Dual L) (hR : ∀ i, radius (D i) hd b r ≤ R) (i) :
      Tame (R/d) r (moments (D i)) := fun m => (moments_tame (D i) hd hb hr m).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hR i) hd.le)
      (pow_nonneg (zero_le_one.trans hr) m))
  have hf₀ := tame_limit (ht D hR) hl
  have hg₀ := tame_limit (ht E hR') hl'
  refine ⟨fun q => size M q*tableValue (ratioTable M q) ((b/d)^2) f₀ g₀,?_,?_⟩
  · apply (size_cont M).mul
    exact table_continuous (A := fun q : Children L k => ratioTable M q)
      (fun i j => (value_path M _ _).div (size_cont M) fun q => (size_pos M q).ne')
      hα hab hs (fun q => table_range M hd hw q) hf₀ hg₀
  intro ε hε
  have hc : 0 < b^(k+1) := by positivity
  filter_upwards [table_uniform hα hab hs (ht D hR) (ht E hR') hf₀ hg₀ hl hl'
    (div_pos hε hc)] with i hi q
  have h := hi (ratioTable M q) (table_range M hd hw q)
  rw [pair_path M (hk i),table_eq (hk i) hα hab (table_range M hd hw q),← mul_sub,abs_mul,
    abs_of_pos (size_pos M q)]
  calc
    _ ≤ b^(k+1)*(ε/b^(k+1)) := mul_le_mul (value_le M hd hw q _ _) h (abs_nonneg _) hc.le
    _ = ε := mul_div_cancel₀ _ hc.ne'

def pointLaw (v : Msg L) : Law L := ⟨Measure.dirac v,inferInstance⟩

def slice (F : PairTest L) (v : Msg L) : C(Msg L,ℝ) :=
  ⟨fun u => F (u,v),F.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem point_action (v : Msg L) (f : C(Msg L,ℝ)) : action (pointLaw v) f = f v := by
  change (∫ u, f u ∂Measure.dirac v) = f v
  rw [integral_dirac]

theorem pair_point (F : PairTest L) (v : Msg L) :
    pair D (action (pointLaw v)) F = D (slice F v) := by
  change D (partialMap (action (pointLaw v)) F) = _
  congr 1
  ext u
  exact point_action v (F.curry u)

theorem point_radius (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (v : Msg L) :
    radius (action (pointLaw v)) hd b r ≤ b := by
  apply (radius_max _ hd hb hr).trans
  exact (mul_le_mul_of_nonneg_right (action_norm _) (hd.le.trans hb)).trans_eq (one_mul b)

theorem slice_bound (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hs : pathRate d b r < 1) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (q : Children L k)
    (v : Msg L) :
    |D (slice (pathEntropy M q) v)| ≤
      b^(k+1)*(pathCost d b r*(radius D hd b r/d*(b/d))) := by
  have hp := hd.trans_le hb
  rw [← pair_point]
  apply (path_bound M hk hd hb hr hs hw q).trans
  have h := div_le_div_of_nonneg_right (point_radius hd hb hr v) hd.le
  have hn := div_nonneg (radius_nonneg D hd hb hr) hd.le
  have hc := pathCost_nonneg (r := r) hd hb hs
  gcongr

end Rate
end Visibility

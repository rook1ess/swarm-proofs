module

public import Astra.Chains

@[expose] public section
noncomputable section
namespace Astra.Chain
open MeasureTheory Filter Topology

def window (w : ℕ) (i : ℤ) := Finset.Icc (i-w) (i+w)
def spanSize (w : ℕ) := 2*(w : ℝ)+1
def avg (w : ℕ) (f : ℤ → ℝ) (i : ℤ) := (∑ j ∈ window w i, f j) / spanSize w

theorem size_pos (w : ℕ) : 0 < spanSize w := by unfold spanSize; positivity
theorem window_card (w : ℕ) (i : ℤ) : ((window w i).card : ℝ) = spanSize w := by
  rw [window,Int.card_Icc,show (i+w+1-(i-w)).toNat = 2*w+1 by omega,spanSize]
  push_cast
  rfl

theorem window_symm (w : ℕ) (i j : ℤ) : j ∈ window w i ↔ i ∈ window w j := by
  simp only [window,Finset.mem_Icc]; omega

theorem avg_const (w : ℕ) (i : ℤ) (c : ℝ) : avg w (fun _ => c) i = c := by
  rw [avg, Finset.sum_const,nsmul_eq_mul,window_card,mul_div_cancel_left₀ _ (size_pos w).ne']

theorem avg_const_on (w : ℕ) (i : ℤ) {c : ℝ} {f : ℤ → ℝ}
    (h : ∀ j ∈ window w i, f j = c) : avg w f i = c := by
  rw [avg,Finset.sum_congr rfl (g := fun _ => c) h]
  exact avg_const _ _ _

theorem avg_mono (w : ℕ) (i : ℤ) {f g : ℤ → ℝ}
    (h : ∀ j ∈ window w i, f j ≤ g j) : avg w f i ≤ avg w g i :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (size_pos w).le

theorem avg_shift (w : ℕ) (f : ℤ → ℝ) (i d : ℤ) :
    avg w f (i+d) = avg w (fun j => f (j+d)) i := by
  unfold avg
  congr 1
  refine Finset.sum_bij' (fun j _ => j-d) (fun j _ => j+d) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [window,Finset.mem_Icc]; intros
  all_goals first | omega | congr 1; omega

theorem avg_step (w : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    avg w f (i-1) - avg w f i = (f (i-1-w) - f (i+w))/spanSize w := by
  have he : insert (i+w) (window w (i-1)) = insert (i-1-w) (window w i) := by
    ext j; simp only [window,Finset.mem_insert, Finset.mem_Icc]; omega
  have h₁ : i+w ∉ window w (i-1) := by simp only [window,Finset.mem_Icc]; omega
  have h₂ : i-1-w ∉ window w i := by simp only [window,Finset.mem_Icc]; omega
  have hh := congrArg (fun s : Finset ℤ => ∑ j ∈ s, f j) he
  rw [Finset.sum_insert h₁,Finset.sum_insert h₂] at hh
  rw [avg, avg,← sub_div]
  congr 1
  linarith

variable {L : Type*} [Fintype L]

def averageMeasure (w : ℕ) (x : Profile L) (i : ℤ) : Law L :=
  ⟨ENNReal.ofReal (spanSize w)⁻¹ • ∑ j ∈ window w i, (x j).val.toMeasure, by
    constructor
    rw [smul_apply,sum_apply]
    simp only [measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
    rw [← ENNReal.ofReal_natCast,window_card,
      ← ENNReal.ofReal_mul (inv_pos.mpr (size_pos w)).le,
      inv_mul_cancel₀ (size_pos w).ne', ENNReal.ofReal_one]⟩

theorem average_int (w : ℕ) (x : Profile L) (i : ℤ) {f : Msg L → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂(averageMeasure w x i).toMeasure) =
      avg w (fun j => ∫ v, f v ∂(x j).val.toMeasure) i := by
  change (∫ v, f v ∂(ENNReal.ofReal (spanSize w)⁻¹ •
    ∑ j ∈ window w i, (x j).val.toMeasure)) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (size_pos w)).le,
    integral_finsetSum_measure (fun _ _ => compact_int hf),smul_eq_mul,avg,div_eq_inv_mul]

def mean (w : ℕ) (x : Profile L) (i : ℤ) : Balanced L :=
  ⟨averageMeasure w x i,by
    intro a
    rw [average_int w x i (coord_cont a)]
    exact avg_const_on _ _ fun j _ => (x j).property a⟩

theorem mean_int (w : ℕ) (x : Profile L) (i : ℤ) {f : Msg L → ℝ} (hf : Continuous f) :
    (∫ v, f v ∂(mean w x i).val.toMeasure) =
      avg w (fun j => ∫ v, f v ∂(x j).val.toMeasure) i :=
  average_int w x i hf

theorem mean_cont (w : ℕ) (i : ℤ) : Continuous (fun x : Profile L => mean w x i) := by
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp only [average_int w _ i f.continuous,avg]
  exact (continuous_finsetSum _ (fun j _ =>
    (law_cont f.continuous).comp (continuous_subtype_val.comp (continuous_apply j)))).div_const _

theorem mean_shift (w : ℕ) (x : Profile L) (i d : ℤ) :
    mean w x (i+d) = mean w (fun j => x (j+d)) i := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [mean_int _ _ _ f.continuous,mean_int _ _ _ f.continuous,avg_shift]

theorem mean_const_on (w : ℕ) {x : Profile L} {i : ℤ} {b : Balanced L}
    (h : ∀ j ∈ window w i, x j = b) : mean w x i = b := by
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [mean_int _ _ _ f.continuous]
  exact avg_const_on w i (by intro j hj; rw [h j hj])

theorem mean_limit (w : ℕ) {x : Profile L} {b : Balanced L}
    (h : Tendsto x atTop (𝓝 b)) : Tendsto (mean w x) atTop (𝓝 b) := by
  have hh : Tendsto (fun i : ℤ => fun j : ℤ => x (j+i)) atTop (𝓝 (fun _ => b)) :=
    tendsto_pi_nhds.mpr fun j => h.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have ht := (mean_cont w 0).continuousAt.tendsto.comp hh
  have he : mean w (fun _ => b) 0 = b := mean_const_on w fun _ _ => rfl
  simp only [Function.comp_def,← mean_shift,zero_add,he] at ht
  exact ht

theorem mean_mono (w : ℕ) {x y : Profile L} (h : Le x y) : Le (mean w x) (mean w y) := by
  intro i f hf
  rw [mean_int _ _ _ hf.1,mean_int _ _ _ hf.1]
  exact avg_mono w i fun j _ => h j f hf

theorem mean_decr (w : ℕ) {x : Profile L} (h : Decr x) : Decr (mean w x) := by
  intro i j hij
  rw [show mean w x j = mean w (fun k => x (k+(j-i))) i by
    rw [← mean_shift,show i+(j-i) = j by omega]]
  exact mean_mono w (x := fun k => x (k+(j-i))) (y := x) (fun k => h _ _ (by omega)) i

theorem mean_inv (w : ℕ) {x : Profile L} (h : ∀ j, Invariant (x j).val) (i : ℤ) :
    Invariant (mean w x i).val := by
  intro σ f hf
  rw [mean_int w x i (f := fun u => f (relabel σ u)) (hf.comp (relabel_cont σ)),
    mean_int w x i hf]
  simp only [h _ σ f hf]

end Astra.Chain

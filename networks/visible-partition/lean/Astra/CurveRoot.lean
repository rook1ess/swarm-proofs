module

public import Astra.BoundaryLimit
public import Astra.RateOrder

@[expose] public section
noncomputable section
namespace Astra.Curve
open Filter Topology

variable (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L]
  {b c d : ℝ}

def signal (b c : ℝ) : Sym L :=
  if h : 0 < b ∧ 0 < c then
    ⟨c/(b+c),div_pos h.2 (add_pos h.1 h.2),
      (div_lt_one (add_pos h.1 h.2)).mpr (lt_add_of_pos_left c h.1)⟩
  else ⟨1/2,by constructor <;> norm_num⟩

omit [DecidableEq L] [Nontrivial L] in
theorem signal_eq (hb : 0 < b) (hc : 0 < c) : (signal L b c).r = c/(b+c) := by
  rw [signal,dite_eq_left ⟨hb,hc⟩]

def level (b c : ℝ) := (signal L b c).r*(signal L b c).threshold

theorem level_cont (hq : 5 ≤ Fintype.card L) (hb : 0 < b) :
    ContinuousOn (level L b) (Set.Ioi 0) := by
  intro c hc
  have hh : 0 < c := hc
  have he' : Tendsto (fun x => (signal L b x).r) (𝓝[Set.Ioi 0] c) (𝓝 (signal L b c).r) := by
    rw [signal_eq L hb hh]
    have hl : Tendsto (fun x : ℝ => x) (𝓝[Set.Ioi 0] c) (𝓝 c) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply Tendsto.congr' _ (hl.div (hl.const_add b) (add_pos hb hh).ne')
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (signal_eq L hb hx).symm
  exact he'.mul (Sym.threshold_limit (X := signal L b) hq he')

theorem level_bounds (hq : 5 ≤ Fintype.card L) (hb : 0 < b) (hc : 0 < c) :
    1 ≤ level L b c ∧ level L b c*c < b+c := by
  let S := signal L b c
  have hh := (S.threshold_bounds hq).1
  have he : S.r*(b+c) = c := by
    unfold S
    rw [signal_eq L hb hc,div_mul_cancel₀ _ (by positivity)]
  constructor
  · exact ((inv_le_iff_one_le_mul₀ S.hr.1).mp hh).trans_eq (mul_comm _ _)
  change S.r*S.threshold*c < _
  have hs := mul_lt_mul_of_pos_right (S.strict_KS hq) (add_pos hb hc)
  linarith only [hs,congrArg (fun r => S.r*S.threshold*r) he]

theorem level_anti (hq : 5 ≤ Fintype.card L) (hb : 0 < b) (hc : 0 < c) (hcd : c ≤ d) :
    level L b d ≤ level L b c := by
  apply Sym.signal_order _ _ hq
  have hd := hc.trans_le hcd
  rw [signal_eq L hb hc,signal_eq L hb hd,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcd hb.le]

theorem has_root (hq : 5 ≤ Fintype.card L) (hb : 0 < b) :
    ∃ c ∈ Set.Icc (1:ℝ) (b+1), level L b c = c := by
  have ha := level_cont L hq hb
  have hc := (ha.sub continuousOn_id).mono (show Set.Icc (1:ℝ) (b+1) ⊆ Set.Ioi 0 from
    fun _ h => zero_lt_one.trans_le h.1)
  have he : level L b (b+1) ≤ b+1 := by
    apply le_of_mul_le_mul_right _ (show 0 < b+1 by positivity)
    nlinarith only [(level_bounds L hq hb (by positivity : 0 < b+1)).2,sq_nonneg b]
  obtain ⟨c,hc,h⟩ := intermediate_value_Icc' (show 1 ≤ b+1 by linarith) hc
    (show (0:ℝ) ∈ Set.Icc (level L b (b+1)-(b+1)) (level L b 1-1) from
      ⟨sub_nonpos.mpr he,sub_nonneg.mpr (level_bounds L hq hb zero_lt_one).1⟩)
  exact ⟨c,hc,sub_eq_zero.mp h⟩

end Astra.Curve

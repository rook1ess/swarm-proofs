module
public import Visibility.RateRead
public import Visibility.WindowControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The marks used by the clock have likelihood ratios in the box. Hence their mean
cost is Lipschitz in the norm, without any order between the two laws.
-/
namespace Rate
open Real ReplicaMetric MarkFlow Pin SBM Astra.Binary
universe u v
variable {L : Type u} [Fintype L] {d b r s : ℝ} {g : L → ℝ}

def likelihood {Z : Type*} [Fintype Z] (H : Side L Z) (y : Z) (a : L) :=
  (H.kernel a).weight y/H.base.weight y

def Tuned {Z : Type*} [Fintype Z] (d b : ℝ) (H : Side L Z) :=
  ∀ y, ReplicaMetric.Box d b (likelihood H y)

section cost
variable {Z : Type*} [Fintype Z] (H : Side L Z)

theorem tuned_cost : costTest H = ∑ y, H.base.weight y • lam (likelihood H y) := by
  ext u
  have h := H.cost_join u one_pos
  have hv : Λ 1 = 0 := by simp [Λ]
  simp only [one_mul,hv,zero_add] at h
  rw [ContinuousMap.sum_apply]
  change H.cost u = _
  rw [← h,expect]
  apply Finset.sum_congr rfl
  intro y _
  have he : H.ratio y u = linearTest (likelihood H y) u := by
    unfold Side.ratio Side.weight linearTest likelihood
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he]
  rfl

theorem tuned_bound [Nonempty L] {D : Dual L} (hk : Kills D) (hd : 0 < d) (hb : d ≤ b)
    (hr : 1 ≤ r) (hs : pathRate d b r < 1) (h : Tuned d b H) :
    |D (costTest H)| ≤ readCost d b r*radius D hd b r := by
  rw [tuned_cost,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, H.base.weight y*(readCost d b r*radius D hd b r) := by
      apply Finset.sum_le_sum
      intro y _
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (H.full y)]
      exact mul_le_mul_of_nonneg_left (read_bound hk hd hb hr hs (h y)) (H.full y).le
    _ = _ := by rw [← Finset.sum_mul,H.base.total,one_mul]

end cost

section closure
variable {Y Z I : Type*} [Fintype Y] [Fintype Z] [Fintype I]

omit [Fintype L] in
theorem tuned_fair {W : Side L Y} {V : Side L Z} (hW : Tuned d b W) (hV : Tuned d b V) :
    Tuned d b (MarkFlow.fair W V) := by
  intro y a
  cases y with
  | inl y =>
    change 2⁻¹*(W.kernel a).weight y/(2⁻¹*W.base.weight y) ∈ _
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
    exact hW y a
  | inr z =>
    change 2⁻¹*(V.kernel a).weight z/(2⁻¹*V.base.weight z) ∈ _
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
    exact hV z a

omit [Fintype L] in
theorem tuned_mixture {p : FiniteLaw I} (hp : ∀ i, 0 < p.weight i) {R : I → Side L Z}
    (h : ∀ i, Tuned d b (R i)) : Tuned d b (mixture hp R) := by
  intro y a
  change p.weight y.1*((R y.1).kernel a).weight y.2/(p.weight y.1*(R y.1).base.weight y.2) ∈ _
  rw [mul_div_mul_left _ _ (hp y.1).ne']
  exact h y.1 y.2 a

theorem tuned_noisy [Nonempty L] [DecidableEq L] (hd : d ≤ 1/2) (hb : 2 ≤ b) :
    Tuned d b (noisy (L := L)) := by
  intro y a
  have hc : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have he : likelihood (noisy (L := L)) y a =
      (Fintype.card L:ℝ)/(Fintype.card L+1)*(1+if a=y then 1 else 0) := by
    change ((Fintype.card L:ℝ)+1)⁻¹*(1+if a=y then 1 else 0)/(Fintype.card L:ℝ)⁻¹ = _
    field_simp
  rw [he]
  have h₁ : (1:ℝ)/2 ≤ (Fintype.card L:ℝ)/(Fintype.card L+1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h₂ : (Fintype.card L:ℝ)/(Fintype.card L+1) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith)
  constructor
  · split <;> nlinarith
  · split <;> nlinarith

omit [Fintype L] in
theorem tuned_silent (hd : d ≤ 1) (hb : 1 ≤ b) : Tuned d b (silent L) := by
  intro y a
  change (silent L).base.weight y/(silent L).base.weight y ∈ _
  rw [div_self ((silent L).full y).ne']
  exact ⟨hd,hb⟩

omit [Fintype L] in
theorem tuned_empty (hd : d ≤ 1) (hb : 1 ≤ b) : Tuned d b (Side.empty L) := by
  intro y a
  change (Side.empty L).base.weight y/(Side.empty L).base.weight y ∈ _
  rw [div_self ((Side.empty L).full y).ne']
  exact ⟨hd,hb⟩

omit [Fintype L] in
theorem tuned_binary (h : Admissible d b s g) : Tuned d b (binarySide h) := by
  intro y a
  unfold likelihood
  rw [binary_weight,mul_div_cancel_left₀ _ ((binarySide h).full y).ne']
  split
  · exact h.hg a
  · exact h.ho a

theorem tuned_simultaneous [Nonempty L] [DecidableEq L] (hd : d ≤ 1/2) (hb : 2 ≤ b)
    {R : I → Side L Bool} (h : ∀ i, Tuned d b (R i)) : Tuned d b (simultaneous R) := by
  have h₁ : d ≤ 1 := by linarith
  have h₂ : 1 ≤ b := by linarith
  refine tuned_mixture (uniform_weight (Option I)) fun i => ?_
  apply tuned_fair (tuned_empty h₁ h₂)
  apply tuned_fair _ (tuned_noisy hd hb)
  cases i with
  | none => exact tuned_silent h₁ h₂
  | some i => exact h i

end closure

variable [DecidableEq L] [Nonempty L] (M : SBM L) {T U D : ℝ}

omit [Nonempty L] in
theorem tuned_probes {S : Finset (L → ℝ)} {ε : ℝ} (hd : 0 < d) (hd' : d < 1) (hb : 1 < b)
    (hr : 1 ≤ r) (hS : ∀ g ∈ S, ReplicaMetric.Box d b g) (he : 0 < ε) :
    ∃ (R : S → Side L Bool) (K : ℝ), 0 < K ∧ (∀ i, Tuned d b (R i)) ∧
      ∀ i : S, ∀ D : Dual L, (D (entropyTest hd i.val))^2 ≤
        2*ε^2*radius D hd b r ^ 2 + K*(D (costTest (R i)))^2 := by
  obtain ⟨s,hs,hl,hu,hc⟩ := small_parameter (L := L) hd' hb r he
  have h (i : S) : Admissible d b s i.val :=
    ⟨hd,hs,hS i.val i.property,near_box hl hu (ReplicaMetric.offset_small (hS _ i.property) hd hs.le)⟩
  refine ⟨fun i => binarySide (h i),2*((1+s)/s)^2,by positivity,fun i => tuned_binary (h i),?_⟩
  intro i D
  have hh := replace_cost hd (hd'.trans hb).le hr D (h i) hl hu hc
  rw [← sq_abs (D (entropyTest hd i.val))]
  apply (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
  have hh' (x y : ℝ) : (ε*x+(1+s)/s*|y|)^2 ≤ 2*ε^2*x^2+2*((1+s)/s)^2*y^2 := by
    rw [← sq_abs y]
    linarith only [sq_nonneg (ε*x-(1+s)/s*|y|)]
  exact hh' _ _

theorem tuned_estimate (hT : 0 < T) (hd : 0 < d) (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧ (∀ i, Tuned d b (R i)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ sm : Small (t/n) b, ∀ {O : Type v} [Fintype O] (A : Side L O),
      |graphSlope M A t n - M.H (averageLaw M A t n)| +
        (graphDispersion M A t n hd b r +
         radius (errorMap M A ht.le (averageLaw M A t n)) hd b r ^ 2) ≤
      C*(√((1+kappa M A t n)/n) + probeSum M A R sm (fun i j => (hw i j).2)) := by
  obtain ⟨S,C,hS,hc,he⟩ := finite_field_estimate M hT hd (hl.trans hb) hb.le hr hs hw
  obtain ⟨ε,hε,hu⟩ := small_factor hc.le S.card
  obtain ⟨R,K,hK,ht,h⟩ := tuned_probes hd hl hb hr.le hS hε
  refine ⟨S,R,2*C*(1+K*32),by positivity,ht,?_⟩
  filter_upwards [he] with m hh
  intro _ v hv hT' sm O _ A
  have h₁ := (hh v hv hT' A).2.2
  have hj (i j) := (hw i j).2
  have hx : 0 ≤ graphDispersion M A v m hd b r :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => sq_nonneg _
  exact absorb_probe hx (sq_nonneg _) (sqrt_nonneg _) hc (by positivity : 0 ≤ K*32) hu
    h₁ (abs_nonneg _) (probe_sum_nonneg M A R sm hj) (probe_sum_bound M A hd hS sm hj R hK.le h)

/-- The window estimate, with marks whose likelihood ratios lie in the box. -/
theorem tuned_control (hD : 0 ≤ D) (hT : 0 < T) (hU : 0 ≤ U)
    (hd : 0 < d) (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧ (∀ i, Tuned d b (R i)) ∧
      WindowControl.{v} M R hd hw C D T U r := by
  obtain ⟨S,R,C,hc,htu,hc'⟩ := tuned_estimate.{u,max u v} M hT hd hl hb hr hs hw
  obtain ⟨K,hk,hk'⟩ := envelope_control.{v} M R hd hw hD hT hU hb.le
  refine ⟨S,R,C*K,mul_pos hc hk,htu,?_⟩
  filter_upwards [hc'] with n h
  intro _ t ht ht' sm O _ W hw' z s hp hz hz' hu
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (loss_limit M W (simultaneous R) sm hu hd hw ht
    (hp.trans_le hz).le (hl.trans hb).le hr)
  have he := hk' n t sm ht' W hw' z s hp hz hz'
  have ha := (envelope_limit M W R sm hu (hp.trans_le hz).le).const_mul C
  have hl' : C * envelopeLimit M W R sm hu z <
      C*K*windowSize M W (simultaneous R) sm hu z s + ε := by
    rw [mul_assoc C]
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left he hc.le) hε
  filter_upwards [ha.eventually_lt_const hl'] with p hlp
  let A := augmented W (simultaneous R) n z p
  exact (h t ht ht' sm A).trans ((mul_le_mul_of_nonneg_left
    (envelope_bound M A R sm hu) hc.le).trans hlp.le)

end Rate
end Visibility

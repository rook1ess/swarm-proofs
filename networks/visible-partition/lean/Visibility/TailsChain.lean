module
public import Visibility.TailsLock

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The lower estimate for a probe that is part of the data, and the choice of the
strengths of finitely many probes. -/

set_option linter.unusedSectionVars false

namespace Tails
open MeasureTheory Real Pin Side MarkFlow Visibility.Star
open ReplicaMetric (costTest)
universe u
variable {L : Type u} [Fintype L] [DecidableEq L]

theorem eval_neg (f : C(Msg L,ℝ)) (μ : Law L) : eval (-f) μ = -eval f μ := integral_neg _

theorem missed_nonneg {X Y Z Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω] {n : ℕ}
    (A : Side X Ω) (W : Fin n → Side X Y) (E : Side X Z) (P : FiniteLaw X)
    (z : (Ω × (Fin n → Y)) × Z) : 0 ≤ missed A W E P z :=
  Finset.sum_nonneg fun i _ => Pin.kl_nonneg ((W i).output_pos _) ((W i).output_pos _)

variable {M : SBM L} {t : ℝ} {Y Z : Type} [Fintype Y] [Fintype Z] (B : Side L Y)
  (H : Side L Bool) (ht : 0 < t)

theorem lower_lock {z c : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : z*c < (B.append (gate H hz)).peak M ht.le-B.peak M ht.le) (E : Side L Z) :
    Above ((B.append (gate H hz)).append E) M t (-(costTest H)) (-c) := by
  have : Nonempty L := M.inhabited
  obtain ⟨d₀,b,hd₀,hb,hw₀⟩ := M.two_sided_bound
  let d := min d₀ 1
  have hd : 0 < d := lt_min hd₀ one_pos
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hM (a i) : M.kernel a i ∈ Set.Icc d b := ⟨(min_le_left _ _).trans (hw₀ a i).1,(hw₀ a i).2⟩
  have hub (a i) := (hM a i).2
  obtain ⟨D₁,hD₁,hB⟩ := B.direct_bound
  obtain ⟨D₂,hD₂,hH⟩ := H.direct_bound
  let D := D₁+D₂
  have hD : 0 < D := add_pos hD₁ hD₂
  let C := noiseRate t b d D
  let δ := noiseRange b d D
  have hwd := GraphKL.width_pos hd hb₀
  have hC : 0 ≤ C := by unfold C noiseRate SBM.expRate; positivity
  have hδ : 0 < δ := by unfold δ noiseRange; positivity
  let τ := (B.append (gate H hz)).peak M ht.le-B.peak M ht.le-z*c
  have hτ : 0 < τ := sub_pos.mpr h
  let s := min δ (τ/(6*(C+D₂^2+1)))
  have hs : 0 < s := lt_min hδ (by positivity)
  have hs₁ : s ≤ δ := min_le_left _ _
  have hs₂ : C*s+D₂^2*s ≤ τ/6 := by
    have : s ≤ τ/(6*(C+D₂^2+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let η := τ*s/9
  have hη : 0 < η := by unfold η; positivity
  have hη₂ : η/s = τ/9 := by unfold η; field_simp
  refine ⟨η,hη,?_⟩
  have l₁ := (Metric.tendsto_nhds.mp (B.peak_limit M ht)) (τ/6) (by positivity)
  have l₂ := (Metric.tendsto_nhds.mp ((B.append (gate H hz)).peak_limit M ht)) (τ/6) (by positivity)
  filter_upwards [SBM.small_eventually ht hb,l₁,l₂] with n hn h₁ h₂ _ g hg ha
  have hn₀ := hn.1
  have sm := hn.2
  let P := M.iid n
  let A := B.data M sm hub
  let T := (gate H hz).column n
  let K := (A.append T).append (E.column n)
  let R := ((B.append (gate H hz)).append E).data M sm hub
  let e : K.Iso R := ((B.layer M (gate H hz) sm hub).prod (Iso.refl (E.column n))).trans
    ((B.append (gate H hz)).layer M E sm hub)
  have q₁ : Light P A (n*C) δ :=
    B.data_light M hn₀ hd hd₁ sm hM hD fun a y => (hB a y).trans (by unfold D; linarith)
  have q₂ : Light P (A.append T) (n*C) δ :=
    ((B.append (gate H hz)).data_light M hn₀ hd hd₁ sm hM hD
      (append_direct B (gate H hz) hB (gate_direct H hz hD₂.le hH))).iso (B.layer M _ sm hub)
  let O := P.output R.kernel
  change exp (-(η*n)) ≤ O.expect g at ha
  have hm : 0 ≤ O.expect g := O.expect_nonneg fun z => (hg z).1
  have ma : (P.output K.kernel).expect (fun w => g (e.e w)) = O.expect g := carry_mass e P g
  have bw := backward (η := η*n) (B := D₂) A (fun i : Fin n => (gate H hz).atLabel i) (E.column n)
    (g := fun w => g (e.e w)) (fun w => hg _) (ma.symm ▸ ha) q₁ q₂ hD₂
    (fun i Q y => Side.score_le ((gate H hz).atLabel i) Q
      (fun x y => gate_direct H hz hD₂.le hH (x i) y) y) hs hs₁
  have e₁ : (P.output K.kernel).expect (fun w => g (e.e w)*
      ∑ i, ((gate H hz).atLabel i).info (P.posterior K.kernel w)) =
      n*z*O.expect fun z => g z*eval (costTest H) (SBM.emp (P.posterior R.kernel z)) := by
    rw [← expect_mul_left]
    refine (carry e P g fun Q => ∑ i, ((gate H hz).atLabel i).info Q).trans ?_
    refine expect_congr _ fun w => ?_
    rw [Side.sum_info,gate_average]
    change g w*(n*(z*eval (costTest H) _)) = _
    ring
  have e₂ : 0 ≤ (P.output K.kernel).expect (fun w => g (e.e w)*
      missed A (fun i : Fin n => (gate H hz).atLabel i) (E.column n) P w) :=
    expect_nonneg _ fun w => mul_nonneg (hg _).1 (missed_nonneg _ _ _ _ _)
  have b₁ : O.expect g*(condition A.kernel T.info P-
      (2*(n*C*s+η*n/s)+(n*(2*D₂^2)*s+η*n/s))) ≤
      n*z*O.expect fun z => g z*eval (costTest H) (SBM.emp (P.posterior R.kernel z)) := by
    rw [← e₁,← ma]
    exact (le_add_of_nonneg_right e₂).trans bw
  rw [show condition A.kernel T.info P = n*((B.append (gate H hz)).observedKL M t n-
    B.observedKL M t n) from gain_observed M B (gate H hz) sm hub] at b₁
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  have low : n*(z*c) ≤ n*((B.append (gate H hz)).observedKL M t n-B.observedKL M t n)-
      (2*(n*C*s+η*n/s)+(n*(2*D₂^2)*s+η*n/s)) := by
    have h₅ : 2*(n*C*s+η*n/s)+(n*(2*D₂^2)*s+η*n/s) =
        n*(2*(C*s+D₂^2*s)+3*(η/s)) := by ring
    rw [h₅,hη₂,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hn₀.le
    have : τ = (B.append (gate H hz)).peak M ht.le-B.peak M ht.le-z*c := rfl
    linarith [h₁.2,h₂.1]
  have fin := (mul_le_mul_of_nonneg_left low hm).trans b₁
  have hnz : 0 < n*z := mul_pos hn₀ hz.1
  change O.expect (fun z => g z*eval (-(costTest H)) (SBM.emp (P.posterior R.kernel z))) ≤
    O.expect g*(-c)
  have e₃ : O.expect (fun z => g z*eval (-(costTest H)) (SBM.emp (P.posterior R.kernel z))) =
      -O.expect fun z => g z*eval (costTest H) (SBM.emp (P.posterior R.kernel z)) := by
    rw [← expect_neg]
    exact expect_congr _ fun z => by rw [eval_neg]; ring
  rw [e₃,mul_neg]
  apply neg_le_neg
  apply le_of_mul_le_mul_left _ hnz
  linarith

/-- The averages of a probe are fixed up to a small error. -/
def Tight {Y : Type} [Fintype Y] (B : Side L Y) (M : SBM L) {t : ℝ} (ht : 0 < t)
    (H : Side L Bool) (m κ : ℝ) : Prop :=
  (∀ x, B.Best M ht.le x → |H.average x.val-m| ≤ κ) ∧
    Above B M t (costTest H) (m+κ) ∧ Above B M t (-(costTest H)) (-(m-κ))

theorem Tight.iso {B : Side L Y} {B' : Side L Z} {H : Side L Bool} {ht : 0 < t} {m κ : ℝ}
    (e : B.Iso B') (h : Tight B' M ht H m κ) : Tight B M ht H m κ :=
  ⟨fun x hx => h.1 x (e.best hx),h.2.1.iso e,h.2.2.iso e⟩

/-- A thin layer of one probe fixes its average, also after still thinner layers. -/
theorem lock_one {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ∃ (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) (m q : ℝ), 0 < q ∧ z*girth H ≤ r ∧
      ∀ {Z : Type} [Fintype Z] (E : Side L Z), (∀ u, E.cost u ≤ q) →
        Tight ((B.append (gate H hz)).append E) M ht H m κ := by
  let G := girth H
  have hG : 0 < G := girth_pos H
  let w := min (1/2) (r/G)
  have hw : 0 < w := lt_min (by norm_num) (by positivity)
  have hw₁ : w ≤ 1/2 := min_le_left _ _
  have hw₂ : w*G ≤ r := by
    have : w ≤ r/G := min_le_right _ _
    rwa [le_div_iff₀ hG] at this
  let ρ := min (1/2) (κ/(8*G))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₁ : ρ ≤ 1/2 := min_le_left _ _
  have hρ₂ : ρ*G ≤ κ/8 := by
    have : ρ ≤ κ/(8*G) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (G/(κ/8))
  rw [div_lt_iff₀ (by positivity)] at hK
  let ζ := fun k : ℕ => w*ρ^k
  have hζ (k : ℕ) : 0 < ζ k := mul_pos hw (pow_pos hρ k)
  have hζw (k : ℕ) : ζ k ≤ w :=
    mul_le_of_le_one_right hw.le (pow_le_one₀ hρ.le (hρ₁.trans (by norm_num)))
  have hζi (k : ℕ) : ζ k ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨hζ k,(hζw k).trans_lt (hw₁.trans_lt (by norm_num))⟩
  let p := B.peak M ht.le
  let f := fun k : ℕ => (B.append (gate H (hζi k))).peak M ht.le
  have hf (k : ℕ) : p ≤ f k ∧ f k ≤ p+ζ k*G :=
    ⟨B.peak_mono _ M ht.le,B.peak_cap _ M ht.le (gate_thin H (hζi k)).1⟩
  let a := fun k : ℕ => (f k-p)/ζ k
  have ha (k : ℕ) : ζ k*a k = f k-p := mul_div_cancel₀ _ (hζ k).ne'
  obtain ⟨k,_,hk⟩ := scale_choice (a := a) (c := G) (κ := κ/8) (K := K)
    (div_nonneg (sub_nonneg.mpr (hf K).1) (hζ K).le)
    ((div_le_iff₀ (hζ 0)).mpr (by linarith [(hf 0).2])) hK
  let z := ζ (k+1)
  let v := ζ k
  have hz := hζi (k+1)
  have hv := hζi k
  have hzv : z = v*ρ := by unfold z v ζ; rw [pow_succ]; ring
  let m := a k
  have hz₀ : 0 < z := hζ _
  have hv₀ : 0 < v := hζ _
  have hzm : z*(m-κ/8) ≤ f (k+1)-p := by
    rw [← ha (k+1)]
    exact mul_le_mul_of_nonneg_left (by linarith) hz₀.le
  refine ⟨z,hz,m,κ*z/8,by positivity,
    (mul_le_mul_of_nonneg_right (hζw _) hG.le).trans hw₂,?_⟩
  intro Z _ E hE
  let B₁ := B.append (gate H hz)
  let B' := B₁.append E
  have up : (B'.append (gate H hv)).peak M ht.le-B'.peak M ht.le < v*(m+κ) := by
    have h₁ := B₁.peak_late E M ht.le (gate H hv) hE
    have h₂ := B.peak_late (gate H hz) M ht.le (gate H hv) (gate_thin H hz).1
    have h₃ := B₁.peak_mono E M ht.le
    have h₄ := (hf (k+1)).1
    have h₅ : v*m = f k-p := ha k
    have h₆ : z*G ≤ v*(κ/8) := by
      rw [hzv,mul_assoc]
      exact mul_le_mul_of_nonneg_left hρ₂ hv₀.le
    have h₇ : κ*z/8 ≤ v*(κ/8) := by
      have : z ≤ v := by rw [hzv]; exact mul_le_of_le_one_right hv₀.le (hρ₁.trans (by norm_num))
      nlinarith
    change p ≤ B₁.peak M ht.le at h₄
    change (B'.append (gate H hv)).peak M ht.le ≤ (B₁.append (gate H hv)).peak M ht.le+κ*z/8 at h₁
    change (B₁.append (gate H hv)).peak M ht.le ≤ f k+z*G at h₂
    change B₁.peak M ht.le ≤ B'.peak M ht.le at h₃
    have h₈ := mul_pos hv₀ hκ
    linarith
  refine ⟨fun x hx => ?_,upper_lock M B' H ht hv up,?_⟩
  · have h₁ := B'.peak_gain (gate H hv) hx
    rw [gate_average] at h₁
    have h₂ : H.average x.val ≤ m+κ := by
      apply le_of_mul_le_mul_left _ hv₀
      linarith
    have hx' := (Iso.rotate B (gate H hz) E).best hx
    have h₃ := (B.append E).peak_loss (gate H hz) hx'
    rw [gate_average,← (Iso.rotate B (gate H hz) E).peak_eq] at h₃
    have h₄ := B₁.peak_mono E M ht.le
    have h₅ := B.peak_cap E M ht.le hE
    change f (k+1) ≤ B'.peak M ht.le at h₄
    change B'.peak M ht.le ≤ (B.append E).peak M ht.le+z*H.average x.val at h₃
    change (B.append E).peak M ht.le ≤ p+κ*z/8 at h₅
    have h₆ : m-κ ≤ H.average x.val := by
      apply le_of_mul_le_mul_left _ hz₀
      have := mul_pos hz₀ hκ
      linarith
    rw [abs_le]
    constructor <;> linarith
  · apply lower_lock B H ht hz _ E
    have := mul_pos hz₀ hκ
    change z*(m-κ) < f (k+1)-p
    linarith

/-- Thin layers of finitely many probes fix all their averages. -/
theorem locks (M : SBM L) {t : ℝ} (ht : 0 < t) (J : Finset (Side L Bool)) :
    ∀ {κ r : ℝ}, 0 < κ → 0 < r → ∀ {Y : Type} [Fintype Y] (B : Side L Y),
      ∃ (Z : Type) (_ : Fintype Z) (E : Side L Z), Thin E r ∧
        ∀ H ∈ J, ∃ m, Tight (B.append E) M ht H m κ := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro κ r _ hr Y _ B
    exact ⟨Unit,inferInstance,empty L,empty_thin.mono hr.le,fun H hH => absurd hH (by simp)⟩
  | @insert H J _ ih =>
    intro κ r hκ hr Y _ B
    obtain ⟨z,hz,m,q,hq,hzr,h⟩ := lock_one (M := M) B H ht hκ (half_pos hr)
    obtain ⟨Z,_,E,hE,hJ⟩ := ih hκ (lt_min hq (half_pos hr)) (B.append (gate H hz))
    refine ⟨(Bool ⊕ Unit) × Z,inferInstance,(gate H hz).append E,?_,?_⟩
    · apply (((gate_thin H hz).mono hzr).append (hE.mono (min_le_right _ _))).mono
      linarith
    · intro H' hH'
      have e := (Iso.assoc B (gate H hz) E).symm
      rcases Finset.mem_insert.mp hH' with rfl | hH'
      · exact ⟨m,(h E fun u => (hE.1 u).trans (min_le_left _ _)).iso e⟩
      · obtain ⟨m',hm'⟩ := hJ H' hH'
        exact ⟨m',hm'.iso e⟩

end Tails
end Visibility

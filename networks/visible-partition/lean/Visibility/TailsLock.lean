module
public import Visibility.TailsProbe
public import Visibility.TailsGoal

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Thin layers of probes, chosen one after the other on smaller and smaller
scales, fix the averages of all the probes: under every weight of the data that is
not exponentially small, and under every steady law of maximal potential. -/

set_option linter.unusedSectionVars false

namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y]

/-- The data of a graph whose vertices carry the outputs of a channel. -/
def seen (B : Side L Y) (M : SBM L) (t : ℝ) (n : ℕ) (x : Labels n L) :
    FiniteLaw ((Fin n → Y) × Graph n) :=
  ((B.column n).kernel x).bind fun _ => M.channel t x

end Side

namespace Tails
open MeasureTheory Real Pin Side MarkFlow Visibility.Star
open ReplicaMetric (costTest)
universe u
variable {L : Type u} [Fintype L] [DecidableEq L]

/-- Under a weight of the data that is not exponentially small, a functional of
the empirical law of the posteriors has a mean of at most `c`. -/
def Above {Y : Type*} [Fintype Y] (B : Side L Y) (M : SBM L) (t : ℝ) (f : C(Msg L,ℝ))
    (c : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (g : (Fin n → Y) × Graph n → ℝ),
    (∀ z, g z ∈ Set.Icc (0:ℝ) 1) →
    exp (-(η*n)) ≤ ((M.iid n).output (B.seen M t n)).expect g →
    ((M.iid n).output (B.seen M t n)).expect
      (fun z => g z*eval f (SBM.emp ((M.iid n).posterior (B.seen M t n) z))) ≤
      ((M.iid n).output (B.seen M t n)).expect g*c

section transport
variable {X Ω Ω' : Type*} [Fintype X] [Fintype Ω] [Fintype Ω'] {A : Side X Ω} {R : Side X Ω'}

theorem carry (e : A.Iso R) (P : FiniteLaw X) (g : Ω' → ℝ) (F : Eval X) :
    (P.output A.kernel).expect (fun z => g (e.e z)*F (P.posterior A.kernel z)) =
      (P.output R.kernel).expect fun w => g w*F (P.posterior R.kernel w) := by
  apply Fintype.sum_equiv e.e
  intro z
  dsimp only
  rw [e.output,e.post]

theorem carry_mass (e : A.Iso R) (P : FiniteLaw X) (g : Ω' → ℝ) :
    (P.output A.kernel).expect (fun z => g (e.e z)) = (P.output R.kernel).expect g := by
  apply Fintype.sum_equiv e.e
  intro z
  dsimp only
  rw [e.output]

end transport

variable {M : SBM L} {t : ℝ}

theorem seen_iso {Y Z : Type*} [Fintype Y] [Fintype Z] {B : Side L Y} {B' : Side L Z}
    (e : B.Iso B') {n : ℕ} (x : Labels n L) (z : (Fin n → Y) × Graph n) :
    (B.seen M t n x).weight z =
      (B'.seen M t n x).weight ((e.column n).e z.1,z.2) :=
  congrArg (· * (M.channel t x).weight z.2) ((e.column n).channel x z.1)

theorem Above.iso {Y Z : Type*} [Fintype Y] [Fintype Z] {B : Side L Y} {B' : Side L Z}
    {f : C(Msg L,ℝ)} {c : ℝ} (e : B.Iso B') (h : Above B' M t f c) : Above B M t f c := by
  obtain ⟨η,hη,h⟩ := h
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with n hn _ g hg ha
  let P := M.iid n
  let k : (Fin n → Y) × Graph n ≃ (Fin n → Z) × Graph n :=
    (e.column n).e.prodCongr (Equiv.refl _)
  have hk (x : Labels n L) (z) : (B.seen M t n x).weight z = (B'.seen M t n x).weight (k z) :=
    seen_iso e x z
  have ho (z) : (P.output (B.seen M t n)).weight z = (P.output (B'.seen M t n)).weight (k z) :=
    expect_congr _ fun x => hk x z
  have hp (z) : P.posterior (B.seen M t n) z = P.posterior (B'.seen M t n) (k z) := by
    apply weights_ext
    intro x
    simp only [FiniteLaw.posterior,ho,hk]
  have h₁ (F : (Fin n → Y) × Graph n → ℝ) : (P.output (B.seen M t n)).expect F =
      (P.output (B'.seen M t n)).expect fun w => F (k.symm w) := by
    apply Fintype.sum_equiv k
    intro z
    dsimp only
    rw [ho,k.symm_apply_apply]
  have h₂ := hn (fun w => g (k.symm w)) (fun w => hg _) (by rw [← h₁ g]; exact ha)
  have h₃ : (P.output (B.seen M t n)).expect
      (fun z => g z*eval f (SBM.emp (P.posterior (B.seen M t n) z))) =
      (P.output (B'.seen M t n)).expect fun w => g (k.symm w)*
        eval f (SBM.emp (P.posterior (B'.seen M t n) w)) := by
    rw [h₁]
    refine expect_congr _ fun w => ?_
    rw [hp,k.apply_symm_apply]
  change (P.output (B.seen M t n)).expect _ ≤ (P.output (B.seen M t n)).expect g*c
  rw [h₃,h₁ g]
  exact h₂

/-- One threshold serves a finite family. -/
theorem above_all {Y ι : Type*} [Fintype Y] {B : Side L Y} (J : Finset ι) {F : ι → C(Msg L,ℝ)}
    {c : ι → ℝ} (h : ∀ i ∈ J, Above B M t (F i) (c i)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (g : (Fin n → Y) × Graph n → ℝ),
      (∀ z, g z ∈ Set.Icc (0:ℝ) 1) →
      exp (-(η*n)) ≤ ((M.iid n).output (B.seen M t n)).expect g → ∀ i ∈ J,
      ((M.iid n).output (B.seen M t n)).expect
        (fun z => g z*eval (F i) (SBM.emp ((M.iid n).posterior (B.seen M t n) z))) ≤
        ((M.iid n).output (B.seen M t n)).expect g*c i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun n _ g _ _ i hi => absurd hi (by simp)⟩
  | @insert j J hj ih =>
    obtain ⟨η,hη,h₁⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ξ,hξ,h₂⟩ := h j (Finset.mem_insert_self _ _)
    refine ⟨min η ξ,lt_min hη hξ,?_⟩
    filter_upwards [h₁,h₂] with n h₃ h₄ _ g hg ha i hi
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have le {r : ℝ} (hr : min η ξ ≤ r) : exp (-(r*n)) ≤ exp (-(min η ξ*n)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr hn))
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h₄ g hg ((le (min_le_right _ _)).trans ha)
    · exact h₃ g hg ((le (min_le_left _ _)).trans ha) i hi

section bounds
variable {Y Z : Type} [Fintype Y] [Fintype Z] (B : Side L Y) (H : Side L Bool) (M) (ht : 0 < t)

theorem gain_observed {n : ℕ} [NeZero n] {b : ℝ} (V : Side L Z) (sm : Astra.Binary.Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) :
    condition (B.data M sm hu).kernel (V.column n).info (M.iid n) =
      n*((B.append V).observedKL M t n-B.observedKL M t n) := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h₁ := (B.data M sm hu).append_info (V.column n) (M.iid n)
  rw [(B.layer M V sm hu).info_eq,← (B.append V).data_price M sm hu,
    ← B.data_price M sm hu] at h₁
  unfold observedKL
  field_simp
  linarith

theorem upper_lock {v c : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (h : (B.append (gate H hv)).peak M ht.le-B.peak M ht.le < v*c) :
    Above B M t (costTest H) c := by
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
  let τ := v*c-((B.append (gate H hv)).peak M ht.le-B.peak M ht.le)
  have hτ : 0 < τ := sub_pos.mpr h
  let s := min δ (τ/(6*(C+1)))
  have hs : 0 < s := lt_min hδ (by positivity)
  have hs₁ : s ≤ δ := min_le_left _ _
  have hs₂ : C*s ≤ τ/6 := by
    have : s ≤ τ/(6*(C+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let η := τ*s/6
  have hη : 0 < η := by unfold η; positivity
  have hη₂ : η/s = τ/6 := by unfold η; field_simp
  refine ⟨η,hη,?_⟩
  have l₁ := (Metric.tendsto_nhds.mp (B.peak_limit M ht)) (τ/6) (by positivity)
  have l₂ := (Metric.tendsto_nhds.mp ((B.append (gate H hv)).peak_limit M ht)) (τ/6) (by positivity)
  filter_upwards [SBM.small_eventually ht hb,l₁,l₂] with n hn h₁ h₂ _ g hg ha
  have hn₀ := hn.1
  have sm := hn.2
  let P := M.iid n
  let A := B.data M sm hub
  let V := (gate H hv).column n
  have q₁ : Light P A (n*C) δ :=
    B.data_light M hn₀ hd hd₁ sm hM hD fun a y => (hB a y).trans (by unfold D; linarith)
  have q₂ : Light P (A.append V) (n*C) δ :=
    ((B.append (gate H hv)).data_light M hn₀ hd hd₁ sm hM hD
      (append_direct B (gate H hv) hB (gate_direct H hv hD₂.le hH))).iso (B.layer M _ sm hub)
  let O := P.output A.kernel
  change exp (-(η*n)) ≤ O.expect g at ha
  have fw := forward (η := η*n) A V hg ha q₁ q₂ hs hs₁
  rw [show condition A.kernel V.info P = n*((B.append (gate H hv)).observedKL M t n-
    B.observedKL M t n) from gain_observed M B (gate H hv) sm hub] at fw
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  have hm : 0 ≤ O.expect g := O.expect_nonneg fun z => (hg z).1
  have low : n*v*O.expect (fun z => g z*eval (costTest H) (SBM.emp (P.posterior A.kernel z))) ≤
      O.expect fun z => g z*V.info (P.posterior A.kernel z) := by
    rw [← expect_mul_left]
    refine expect_mono _ fun z => ?_
    have h₃ := (gate H hv).column_lower (P.posterior A.kernel z)
    rw [gate_average] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (hg z).1
    refine Eq.trans_le ?_ h₄
    change _ = g z*(n*(v*eval (costTest H) _))
    ring
  have up : n*((B.append (gate H hv)).observedKL M t n-B.observedKL M t n)+
      2*(n*C*s+η*n/s) ≤ n*(v*c) := by
    have h₅ : 2*(n*C*s+η*n/s) = n*(2*(C*s)+2*(η/s)) := by ring
    rw [h₅,hη₂,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hn₀.le
    have : τ = v*c-((B.append (gate H hv)).peak M ht.le-B.peak M ht.le) := rfl
    linarith [h₁.1,h₂.2]
  have fin := low.trans (fw.trans (mul_le_mul_of_nonneg_left up hm))
  have hnv : 0 < n*v := mul_pos hn₀ hv.1
  change O.expect (fun z => g z*eval (costTest H) (SBM.emp (P.posterior A.kernel z))) ≤
    O.expect g*c
  apply le_of_mul_le_mul_left _ hnv
  linarith

end bounds

end Tails
end Visibility

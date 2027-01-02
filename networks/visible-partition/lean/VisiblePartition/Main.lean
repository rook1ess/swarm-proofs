module
public import VisiblePartition.Partitions

/-!
# The theorems of the statement

Each theorem has the same name and type as in `Challenge.lean`. The proofs are the theorems of
`Visibility/`, moved from the density `t` to the density `t * n / (n - 1)`.
-/

@[expose] public section
noncomputable section
namespace VisiblePartition
open Finset Filter Topology
open scoped Classical
open Astra (FiniteLaw Edge Controls)
open Visibility (SBM Grouping)

universe u

/-! ### Partitions and the limit -/

section partitions
variable {L : Type u} [Fintype L] (M : Model L) {t : ℝ}

theorem visible_partitions (ht : 0 < t) :
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t} (M.VMinus t) ∧
    IsGreatest {r | M.Equitable r ∧ (M.quotient r).F t = M.F t ∧
      (M.quotient r).slope t = M.slope t} (M.V t) ∧
    M.V t ≤ M.VMinus t ∧ (∀ s, 0 < s → s < t → M.VMinus t ≤ M.V s) ∧
    ∀ᶠ s in 𝓝[<] t, M.V s = M.VMinus t := by
  rw [M.VMinus_eq ht, M.V_eq ht]
  refine ⟨M.left_greatest ht, M.now_greatest ht, M.sbm.left_now ht, fun s hs hst => ?_, ?_⟩
  · rw [M.V_eq hs]
    exact M.sbm.now_left hs hst
  · obtain ⟨s, hs, hst, h⟩ := M.sbm.left_stable ht
    filter_upwards [Ioo_mem_nhdsLT hst] with v hv
    rw [M.V_eq (hs.trans hv.1)]
    exact (h v hv.1 hv.2).2

theorem splitting_subset :
    {t | 0 < t ∧ ¬ ∀ᶠ s in 𝓝 t, M.V s = M.V t} ⊆ Visibility.Splits M.sbm.leftRel := by
  rintro t ⟨ht, h⟩
  rw [M.sbm.same_splits]
  by_contra hn
  apply h
  have hn' : ∃ s v, 0 < s ∧ s < t ∧ t < v ∧ M.sbm.nowRel s = M.sbm.nowRel v := by
    by_contra hc
    push Not at hc
    exact hn ⟨ht, hc⟩
  obtain ⟨s, v, hs, hst, htv, he⟩ := hn'
  have key (w : ℝ) (hw : w ∈ Set.Ioo s v) : M.V w = M.sbm.nowRel v := by
    rw [M.V_eq (hs.trans hw.1)]
    refine le_antisymm ?_ fun a b => M.sbm.now_refines w v (hs.trans hw.1) hw.2 a b
    rw [← he]
    exact fun a b => M.sbm.now_refines s w hs hw.1 a b
  filter_upwards [Ioo_mem_nhds hst htv] with w hw
  rw [key w hw, key t ⟨hst, htv⟩]

theorem splitting_densities :
    {t | 0 < t ∧ ¬ ∀ᶠ s in 𝓝 t, M.V s = M.V t}.Finite ∧
    {t | 0 < t ∧ ¬ ∀ᶠ s in 𝓝 t, M.V s = M.V t}.ncard < Fintype.card L := by
  have : Nonempty L := M.sbm.inhabited
  obtain ⟨h₁, h₂⟩ := Visibility.split_bound (R := M.sbm.leftRel) M.sbm.left_refines
  refine ⟨h₁.subset (splitting_subset M), ?_⟩
  exact ((Set.ncard_le_ncard (splitting_subset M) h₁).trans h₂).trans_lt
    (Nat.sub_lt Fintype.card_pos one_pos)

theorem entropy_rate :
    (∀ a b, 0 < a → ∃ C, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b, |M.entropy n t - M.F t| ≤ C / √n) ∧
    ∀ t, 0 < t → DifferentiableWithinAt ℝ M.F (Set.Ici t) t := by
  refine ⟨fun a b ha => ?_, fun t ht => (M.right_slope ht).differentiableWithinAt⟩
  obtain ⟨C, h⟩ := M.uniform_error (b := b) ha
  refine ⟨C, h.mono fun n hn t ht => ?_⟩
  rw [M.F_eq (ha.trans_le ht.1)]
  exact hn t ht

end partitions

/-! ### Recovery -/

section recovery
variable {L : Type u} [Fintype L] (M : Model L) {n : ℕ} {t : ℝ}

theorem signal_iff (r : Setoid L) (f : L → ℝ) :
    M.sbm.Signal (proj r) f ↔ ∃ c, M.classMean r f c ≠ 0 := by
  have h (c : Quotient r) :
      M.sbm.classMean (proj r) c f = ∑ a with Quotient.mk r a = c, M.p a * f a := by
    unfold Visibility.SBM.classMean
    rw [sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [M.part_eq]
    by_cases ha : Quotient.mk r a = c
    · rw [ite_eq_left ha, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha, zero_mul]
  unfold Visibility.SBM.Signal Model.classMean
  refine exists_congr fun c => ?_
  rw [h, ne_eq, ne_eq, div_eq_zero_iff]
  simp [(M.mass_pos r c).ne']

/-- A score as a function of the graph of the proof. -/
def ofScore (x : Score n) : Visibility.Score n := fun g => x ((enc n).symm g)

/-- A score of the proof as a function of the network. -/
def toScore (x : Visibility.Score n) : Score n := fun G => x (enc n G)

theorem of_toScore (x : Visibility.Score n) : ofScore (toScore x) = x := by
  funext g
  simp [ofScore, toScore]

theorem wins_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (f : L → ℝ) (ε : ℝ) (x : Score n) :
    (M.prob n t fun σ G => ε < success f σ (x G)) = M.sbm.wins (shift n t) f ε (ofScore x) :=
  M.prob_eq hn ht _

theorem best_eq (hn : 2 ≤ n) (ht : 0 ≤ t) (f : L → ℝ) (ε : ℝ) :
    M.best t f ε n = M.sbm.opt (shift n t) f ε n := by
  have : Nonempty (Score n) := ⟨fun _ _ => ⟨0, by simp⟩⟩
  unfold Model.best
  simp only [wins_eq M hn ht]
  refine le_antisymm (ciSup_le fun x => M.sbm.wins_le _ f ε _) ?_
  refine le_ciSup_of_le ⟨1, ?_⟩ (toScore (M.sbm.best (shift n t) f ε n)) ?_
  · rintro _ ⟨x, rfl⟩
    exact Visibility.prob_le _ _
  · rw [of_toScore]
    exact le_rfl

theorem opt_controls (N : SBM L) (f : L → ℝ) {s t C : ℝ} (hC : 0 < C)
    (hc : Controls (N.joint n s) (N.joint n t) C) (ε : ℝ) :
    N.opt t f ε n ^ 2 ≤ C * N.opt s f ε n ∧ (1 - N.opt t f ε n) ^ 2 ≤ C * (1 - N.opt s f ε n) := by
  constructor
  · let x := N.best t f ε n
    exact (hc _ (Visibility.hit_mem fun z => ε < Visibility.correlation f x z)).trans
      (mul_le_mul_of_nonneg_left (N.wins_le s f ε x) hC.le)
  · let x := N.best s f ε n
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (N.opt_le _ _ _ _))
      (sub_le_sub_left (N.wins_le _ _ _ x) 1) 2).trans ?_
    change (1 - Visibility.prob _ fun z => ε < Visibility.correlation f x z) ^ 2 ≤
      C * (1 - Visibility.prob _ fun z => ε < Visibility.correlation f x z)
    rw [← Visibility.prob_compl, ← Visibility.prob_compl]
    exact hc _ (Visibility.hit_mem _)

theorem intermediate (ht : 0 < t) (f : L → ℝ) (h : M.sbm.Intermediate t f) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < liminf (M.best t f ε) atTop ∧ limsup (M.best t f ε) atTop < 1 := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨C, hC, hc⟩ := both_controls M.sbm ht
  filter_upwards [Ioc_mem_nhdsGT ha] with ε hε
  obtain ⟨h₁, h₂⟩ := h ε hε.1 hε.2
  have he : ∀ᶠ n in atTop, M.best t f ε n = M.sbm.opt (shift n t) f ε n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact best_eq M hn ht.le f ε
  rw [liminf_congr he, limsup_congr he]
  refine gap_transfer hC (fun n => ⟨M.sbm.opt_nonneg t f ε n, M.sbm.opt_le t f ε n⟩)
    (fun n => ⟨M.sbm.opt_nonneg _ _ _ _, M.sbm.opt_le _ _ _ _⟩) ?_ h₁ h₂
  filter_upwards [hc] with n hc
  exact opt_controls M.sbm f hC hc.2 ε

theorem recovery (ht : 0 < t) (f : L → ℝ) :
    ((∃ c, M.classMean (M.VMinus t) f c ≠ 0) → ∃ ε > 0, ∃ x : ∀ n, Score n,
      Tendsto (fun n => M.prob n t fun σ G => ε < success f σ (x n G)) atTop (𝓝 1)) ∧
    ((∀ c, M.classMean (M.VMinus t) f c = 0) → (∃ c, M.classMean (M.V t) f c ≠ 0) →
      ∀ᶠ ε in 𝓝[>] 0, 0 < liminf (M.best t f ε) atTop ∧ limsup (M.best t f ε) atTop < 1) ∧
    ((∀ c, M.classMean (M.V t) f c = 0) → ∀ x : ∀ n, Score n,
      Tendsto (fun n => M.mean n t fun σ G => success f σ (x n G)) atTop (𝓝 0)) := by
  rw [M.VMinus_eq ht, M.V_eq ht]
  have h := M.sbm.recovery_criteria (proj (M.sbm.leftRel t)) (proj (M.sbm.nowRel t)) ht
    (M.left_classes t) (M.now_classes t) f
  rw [signal_iff, signal_iff] at h
  obtain ⟨C, hC, hc⟩ := both_controls M.sbm ht
  refine ⟨fun hs => ?_, fun h₁ h₂ => ?_, fun h₁ x => ?_⟩
  · obtain ⟨ε, hε, x, hx⟩ := h.1.mpr hs
    have h' := one_transfer (P := fun n => M.sbm.joint n t)
      (Q := fun n => M.sbm.joint n (shift n t))
      (A := fun n z => ε < Visibility.correlation f (x n) z) (hc.mono fun _ h => h.1) hx
    refine ⟨ε, hε, fun n => toScore (x n), h'.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [wins_eq M hn ht.le, of_toScore]
    rfl
  · exact intermediate M ht f (h.2.2.2 (fun ⟨c, hc⟩ => hc (h₁ c)) h₂)
  · have hi := h.2.2.1.mp (fun ⟨c, hc⟩ => hc (h₁ c)) fun n => ofScore (x n)
    obtain ⟨B, hB, hf⟩ := Visibility.bounded f
    have h' := mean_transfer (P := fun n => M.sbm.joint n t)
      (Q := fun n => M.sbm.joint n (shift n t)) hB
      (fun n z => ⟨Visibility.corr_nonneg f (ofScore (x n)) z,
        Visibility.corr_bound hB.le hf (ofScore (x n)) z⟩) (hc.mono fun _ h => h.1) hi
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (M.mean_eq hn ht.le fun σ G => success f σ (x n G)).symm

omit [Fintype L] in
theorem avg_eq (σ : Fin n → L) (x : Score n) (g : Astra.Graph n) (a : L) :
    Visibility.SBM.labelAvg a (ofScore x) (σ, g) = labelMean σ (x ((enc n).symm g)) a := by
  unfold Visibility.SBM.labelAvg labelMean
  rw [sum_filter, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * (if σ i = a then (1 : ℝ) else 0) = _
  by_cases h : σ i = a <;> simp [h, ofScore]

theorem told_apart (ht : 0 < t) (a b : L) :
    (∃ ε > 0, ∃ x : ∀ n, Score n, Tendsto (fun n => M.prob n t fun σ G =>
      ε < |labelMean σ (x n G) a - labelMean σ (x n G) b|) atTop (𝓝 1)) ↔ ¬ M.VMinus t a b := by
  rw [M.VMinus_eq ht]
  refine Iff.trans ?_ (M.sbm.pair_criterion ht (a := a) (b := b))
  obtain ⟨C, hC, hc⟩ := both_controls M.sbm ht
  have e (x : ∀ n, Score n) (ε : ℝ) : (fun n => M.prob n t fun σ G =>
      ε < |labelMean σ (x n G) a - labelMean σ (x n G) b|) =ᶠ[atTop]
      fun n => Visibility.prob (M.sbm.joint n (shift n t))
        fun z => ε < Visibility.SBM.labelGap a b (ofScore (x n)) z := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [M.prob_eq hn ht.le]
    congr 1
    funext z
    unfold Visibility.SBM.labelGap
    rw [avg_eq, avg_eq]
  constructor
  · rintro ⟨ε, hε, x, hx⟩
    refine ⟨fun n => ofScore (x n), ε, hε, (Visibility.vanishes_neg_iff _ _).mpr ?_⟩
    exact one_transfer (hc.mono fun _ h => h.2) (hx.congr' (e x ε))
  · rintro ⟨x, ε, hε, hx⟩
    refine ⟨ε, hε, fun n => toScore (x n), Tendsto.congr' (e _ ε).symm ?_⟩
    simp only [of_toScore]
    exact one_transfer (hc.mono fun _ h => h.1) ((Visibility.vanishes_neg_iff _ _).mp hx)

end recovery

/-! ### Learning -/

section learning

/-- An estimate of the proof in the form of the statement. -/
def ofEstimate (y : Visibility.Estimate) : Estimate := ⟨y.size, y.prop, y.strength⟩

/-- An estimate of the statement in the form of the proof. -/
def toEstimate (e : Estimate) : Visibility.Estimate := ⟨e.size, e.p, e.D⟩

section fits
variable {L : Type u} [Fintype L] (M : Model L) {n : ℕ} {t : ℝ}

theorem quotient_p (r : Setoid L) :
    (M.quotient r).p = (M.sbm.quotient (proj r)).prior.weight :=
  congrArg (fun N : SBM (Quotient r) => N.prior.weight) (M.quotient_eq r)

theorem quotient_B (r : Setoid L) : (M.quotient r).B = (M.sbm.quotient (proj r)).kernel :=
  congrArg (fun N : SBM (Quotient r) => N.kernel) (M.quotient_eq r)

theorem within_of_fits (r : Setoid L) (hn : 0 < n) {y : Visibility.Estimate} {R : ℝ}
    (h : Visibility.Fits (M.sbm.quotient (proj r)) t y n R) :
    (ofEstimate y).Within (M.quotient r) t (R / √n) := by
  obtain ⟨e, c, d, hc, hd, hs, h₁, h₂⟩ := h
  have hp : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hc' : c ≤ R / √n := (le_div_iff₀' hp).mpr (by nlinarith)
  have hd' : d ≤ R / √n := (le_div_iff₀' hp).mpr (by nlinarith)
  refine ⟨e, fun a => ?_, fun a b => ?_⟩
  · rw [quotient_p]
    exact (h₁ a).trans hc'
  · rw [quotient_B]
    exact (h₂ a b).trans hd'

theorem renamed_eq {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (N : SBM L) (π : Grouping L C) (e : C ≃ D) :
    (∀ c, (N.quotient (Visibility.SBM.renamed π e)).prior.weight (e c) =
      (N.quotient π).prior.weight c) ∧
    ∀ c d, (N.quotient (Visibility.SBM.renamed π e)).kernel (e c) (e d) =
      (N.quotient π).kernel c d := by
  have hp (c : C) (a : L) :
      N.part (Visibility.SBM.renamed π e) (e c) a = N.part π c a := by
    simp only [Visibility.SBM.part, Visibility.SBM.renamed, Function.comp_apply,
      e.injective.eq_iff]
  have hc (c : C) : (N.coarsePrior (Visibility.SBM.renamed π e)).weight (e c) =
      (N.coarsePrior π).weight c := Finset.sum_congr rfl fun a _ => hp c a
  have hw (c : C) : N.within (Visibility.SBM.renamed π e) (e c) = N.within π c := by
    refine Astra.FiniteLaw.weights_ext fun a => ?_
    change N.part (Visibility.SBM.renamed π e) (e c) a / _ = N.part π c a / _
    rw [hp, hc]
  refine ⟨hc, fun c d => ?_⟩
  change (N.within (Visibility.SBM.renamed π e) (e c)).expect (fun a =>
    (N.within (Visibility.SBM.renamed π e) (e d)).expect fun b => N.kernel a b) = _
  rw [hw, hw]
  rfl

theorem fits_of_within (r : Setoid L) (hn : 0 < n) {m : ℕ} (e : Quotient r ≃ Fin m)
    {y : Estimate} {δ : ℝ} (hδ : 0 ≤ δ) (h : y.Within (M.quotient r) t (δ / √n)) :
    Visibility.Fits (M.sbm.quotient (Visibility.SBM.renamed (proj r) e)) t (toEstimate y) n
      (2 * δ) := by
  obtain ⟨π, h₁, h₂⟩ := h
  have hp : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h₀ : 0 ≤ δ / √(n : ℝ) := div_nonneg hδ hp.le
  obtain ⟨k₁, k₂⟩ := renamed_eq M.sbm (proj r) e
  have key (c : Quotient r) : (e.symm.trans π) (e c) = π c :=
    congrArg π (e.symm_apply_apply c)
  refine ⟨e.symm.trans π, δ / √n, δ / √n, h₀, h₀, ?_, fun a => ?_, fun a b => ?_⟩
  · rw [← two_mul, mul_left_comm, mul_div_cancel₀ _ hp.ne']
  · obtain ⟨c, rfl⟩ := e.surjective a
    rw [k₁, ← quotient_p]
    change |y.p ((e.symm.trans π) (e c)) - (M.quotient r).p c| ≤ _
    rw [key]
    exact h₁ c
  · obtain ⟨c, rfl⟩ := e.surjective a
    obtain ⟨d, rfl⟩ := e.surjective b
    rw [k₂, ← quotient_B]
    change |y.D ((e.symm.trans π) (e c)) ((e.symm.trans π) (e d)) - t * (M.quotient r).B c d| ≤ _
    rw [key, key]
    exact h₂ c d

end fits

theorem learning : ∃ T : ∀ n, SimpleGraph (Fin n) → Estimate,
    ∀ (L : Type u) [Fintype L] (M : Model L) (t : ℝ), 0 < t → ∀ η > 0, ∃ C, ∀ᶠ n : ℕ in atTop,
      1 - η ≤ M.prob n t fun _ G => (T n G).Within (M.quotient (M.VMinus t)) t (C / √n) := by
  refine ⟨fun n G => ofEstimate (Visibility.Net.estimateGraph n (enc n G)),
    fun L _ M t ht η hη => ?_⟩
  rw [M.VMinus_eq ht]
  obtain ⟨C, hC, hc⟩ := both_controls M.sbm ht
  obtain ⟨R, _, h⟩ := M.sbm.universal_rate (proj (M.sbm.leftRel t)) ht (M.left_classes t)
    (η ^ 2 / C) (by positivity)
  refine ⟨R, ?_⟩
  filter_upwards [hc, h, eventually_ge_atTop 2] with n hc h hn
  rw [M.prob_eq hn ht.le]
  let bad := fun g : Astra.Graph n => ¬ Visibility.Fits (M.sbm.quotient (proj (M.sbm.leftRel t))) t
    (Visibility.Net.estimateGraph n g) n R
  have h₁ : Visibility.prob (M.sbm.joint n (shift n t)) (fun z => bad z.2) ≤ η := by
    have e₁ := hc.1 _ (Visibility.hit_mem fun z : Visibility.Sample n L => bad z.2)
    have e₂ : (M.sbm.joint n t).expect (Visibility.hit fun z : Visibility.Sample n L => bad z.2) =
        Visibility.prob (M.sbm.law n t) bad := M.sbm.marginal n t (Visibility.hit bad)
    rw [e₂] at e₁
    have e₃ := e₁.trans (mul_le_mul_of_nonneg_left h hC.le)
    rw [mul_div_cancel₀ _ hC.ne'] at e₃
    exact (sq_le_sq₀ (Visibility.prob_nonneg _ _) hη.le).mp e₃
  have h₂ := Visibility.prob_compl (M.sbm.joint n (shift n t)) fun z => bad z.2
  have h₃ : 1 - η ≤ Visibility.prob (M.sbm.joint n (shift n t)) fun z => ¬ bad z.2 := by
    linarith
  refine h₃.trans (Visibility.prob_mono _ fun z hz => ?_)
  rw [Equiv.apply_symm_apply]
  exact within_of_fits M _ (by omega) (not_not.mp hz)

theorem learning_rate {L : Type u} [Fintype L] (M : Model L)
    (T : ∀ n, SimpleGraph (Fin n) → Estimate) :
    {t | 0 < t ∧ ∀ δ > 0, Tendsto (fun n => M.prob n t fun _ G =>
      (T n G).Within (M.quotient (M.VMinus t)) t (δ / √n)) atTop (𝓝 1)}.Countable := by
  refine (Visibility.rate_limit M.sbm fun n g => toEstimate (T n ((enc n).symm g))).mono ?_
  rintro t ⟨ht, h⟩
  rw [M.VMinus_eq ht] at h
  refine ⟨ht, _, Visibility.SBM.renamed (proj (M.sbm.leftRel t)) (Fintype.equivFin _),
    fun ε hε => ?_⟩
  obtain ⟨C, hC, hc⟩ := both_controls M.sbm ht
  have h₁ := h (ε / 2) (half_pos hε)
  have h₂ : Tendsto (fun n => Visibility.prob (M.sbm.joint n (shift n t)) fun z =>
      (T n ((enc n).symm z.2)).Within (M.quotient (M.sbm.leftRel t)) t (ε / 2 / √n))
      atTop (𝓝 1) := by
    refine h₁.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact M.prob_eq hn ht.le _
  have h₃ := (Visibility.vanishes_neg_iff _ _).mpr (one_transfer (hc.mono fun _ h => h.2) h₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall fun n => Visibility.prob_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine (M.sbm.marginal n t (Visibility.hit _)).symm.trans_le
    (Visibility.prob_mono (M.sbm.joint n t) fun z hz hw => hz ?_)
  have := fits_of_within M (M.sbm.leftRel t) (by omega) (Fintype.equivFin _) (half_pos hε).le hw
  rwa [mul_div_cancel₀ _ two_ne_zero] at this

end learning

/-! ### Contiguity -/

section contiguity

theorem law_controls {L : Type u} [Fintype L] (N : SBM L) {n : ℕ} {s t C : ℝ}
    (h : Controls (N.joint n s) (N.joint n t) C) : Controls (N.law n s) (N.law n t) C := by
  intro f hf
  rw [← N.marginal, ← N.marginal]
  exact h _ fun z => hf z.2

/-- Independent deletion of edges leads from a density to any smaller one. -/
theorem law_thin {L : Type u} [Fintype L] (N : SBM L) {n : ℕ} {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hsv : s ≤ v) (hn : ∀ x : Astra.Labels n L, ∀ e, N.rate v x e ∈ Set.Icc (0 : ℝ) 1) :
    N.law n s = (N.law n v).output fun g =>
      Visibility.push (Visibility.mask (s / v) (Edge n)) (Visibility.keep g) := by
  have hr : s / v ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs hv.le, (div_le_one hv).mpr hsv⟩
  refine Astra.FiniteLaw.weights_ext fun y => ?_
  let f := fun g : Astra.Graph n => if g = y then (1 : ℝ) else 0
  have ind (p : FiniteLaw (Astra.Graph n)) : p.weight y = p.expect f := by
    simp [f, FiniteLaw.expect]
  rw [ind, ind, Astra.FiniteLaw.output_expect, Astra.Model.law, Astra.Model.law,
    Astra.FiniteLaw.output_expect, Astra.FiniteLaw.output_expect]
  refine FiniteLaw.expect_congr _ fun x => ?_
  have h := Visibility.mask_mean hr (hn x) f
  have he : (fun e => s / v * N.rate v x e) = N.rate s x := by
    funext e
    unfold Astra.Model.rate
    field_simp
  rw [he] at h
  simp only [Visibility.push_mean]
  exact h.symm

theorem kl_below {L K : Type u} [Fintype L] [Fintype K] (N : SBM L) (N' : SBM K) {v : ℝ}
    (hv : 0 < v) : ∀ᶠ n : ℕ in atTop, ∀ s, 0 < s → s ≤ v →
      Visibility.Pin.KL (N.law n s) (N'.law n s) ≤ Visibility.Pin.KL (N.law n v) (N'.law n v) := by
  obtain ⟨b, hb, hu⟩ := N.bound
  obtain ⟨b', hb', hu'⟩ := N'.bound
  let c := max 1 (max b b')
  have hc : 1 ≤ c := le_max_left _ _
  have h₁ (a i) : N.kernel a i ≤ c := (hu a i).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ (a i) : N'.kernel a i ≤ c :=
    (hu' a i).trans ((le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [N.eventually_valid hv.le, N'.eventually_valid hv.le,
    Visibility.SBM.small_eventually hv hc] with n hn hn' hs s hs₀ hsv
  have sm := hs.2.reduce (div_pos hs₀ hs.1) (div_le_div_of_nonneg_right hsv hs.1.le)
  have pos {J : Type u} [Fintype J] (A : SBM J) (hA : ∀ a i, A.kernel a i ≤ c) {w : ℝ}
      (sm : Astra.Binary.Small (w / n) c) (g : Astra.Graph n) : 0 < (A.law n w).weight g :=
    (A.iid n).expect_pos fun x => A.graph_positive sm hA x g
  have e := law_thin N hs₀.le hv hsv hn
  have e' := law_thin N' hs₀.le hv hsv hn'
  have p := pos N h₁ sm
  have p' := pos N' h₂ sm
  rw [e] at p ⊢
  rw [e'] at p' ⊢
  exact Visibility.Pin.kl_output (pos N h₁ hs.2) (pos N' h₂ hs.2) _ p p'

theorem event_eq {L : Type u} [Fintype L] (M : Model L) {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ t)
    (A : Set (SimpleGraph (Fin n))) :
    ∑ G with G ∈ A, M.law n t G =
      Visibility.prob (M.sbm.law n (shift n t)) fun g => (enc n).symm g ∈ A := by
  rw [sum_filter, sum_graphs]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [M.law_eq hn ht, Equiv.apply_symm_apply]
  unfold Visibility.hit
  by_cases h : (enc n).symm g ∈ A <;> simp [h]

theorem contiguity {L : Type u} [Fintype L] (M : Model L) {t : ℝ} (ht : 0 < t) :
    ∃ r : Setoid L, (∀ᶠ s in 𝓝[>] t, M.V s = r) ∧
      (∃ C, ∀ᶠ n in atTop, KL (M.law n t) ((M.quotient r).law n t) ≤ C ∧
        KL ((M.quotient r).law n t) (M.law n t) ≤ C) ∧
      ∀ A : ∀ n, Set (SimpleGraph (Fin n)),
        Tendsto (fun n => ∑ G with G ∈ A n, M.law n t G) atTop (𝓝 0) ↔
        Tendsto (fun n => ∑ G with G ∈ A n, (M.quotient r).law n t G) atTop (𝓝 0) := by
  obtain ⟨b, hb, h⟩ := M.V_above ht
  let r := M.sbm.leftRel b
  have hπ (s : ℝ) (hs : s ∈ Set.Ioo t b) : M.sbm.Classes (proj r) (M.sbm.leftLaw s).val := by
    intro a i
    rw [proj_eq]
    change (M.sbm.leftRel b).r a i ↔ _
    rw [← (h s hs).1]
    rfl
  refine ⟨r, ?_, ?_, fun A => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    exact (h s hs).2
  · obtain ⟨v, htv, hvb⟩ := exists_between hb
    have hv := ht.trans htv
    obtain ⟨⟨B, _, h₁⟩, ⟨B', _, h₂⟩, _⟩ := M.sbm.right_visible (proj r) hv hvb
      fun s hs => hπ s ⟨htv.trans hs.1, hs.2⟩
    refine ⟨max B B', ?_⟩
    filter_upwards [h₁, h₂, kl_below M.sbm (M.sbm.quotient (proj r)) hv,
      kl_below (M.sbm.quotient (proj r)) M.sbm hv, eventually_ge_atTop 2,
      (tendsto_shift t).eventually_le_const htv] with n h₁ h₂ h₃ h₄ hn hs
    have hs₀ := ht.trans_le (shift_ge hn ht.le)
    have e₁ : M.law n t = fun G => (M.sbm.law n (shift n t)).weight (enc n G) :=
      funext (M.law_eq hn ht.le)
    have e₂ : (M.quotient r).law n t =
        fun G => ((M.sbm.quotient (proj r)).law n (shift n t)).weight (enc n G) := by
      funext G
      rw [(M.quotient r).law_eq hn ht.le, M.quotient_eq]
    rw [e₁, e₂, kl_eq, kl_eq]
    exact ⟨((h₃ _ hs₀ hs).trans h₁.2.2).trans (le_max_left _ _),
      ((h₄ _ hs₀ hs).trans h₂.2.2).trans (le_max_right _ _)⟩
  · have hm := (M.sbm.right_visible (proj r) ht hb hπ).2.2 fun n g => (enc n).symm g ∈ A n
    obtain ⟨C, _, hc⟩ := both_controls M.sbm ht
    obtain ⟨C', _, hc'⟩ := both_controls (M.sbm.quotient (proj r)) ht
    have move {K : Type u} [Fintype K] (D : Model K) {C : ℝ}
        (hc : ∀ᶠ n : ℕ in atTop, Controls (D.sbm.joint n t) (D.sbm.joint n (shift n t)) C ∧
          Controls (D.sbm.joint n (shift n t)) (D.sbm.joint n t) C) :
        Tendsto (fun n => ∑ G with G ∈ A n, D.law n t G) atTop (𝓝 0) ↔
        Visibility.Vanishes (Visibility.observe D.sbm t) fun n g => (enc n).symm g ∈ A n := by
      have e : (fun n => ∑ G with G ∈ A n, D.law n t G) =ᶠ[atTop] fun n =>
          Visibility.prob (D.sbm.law n (shift n t)) fun g => (enc n).symm g ∈ A n := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact event_eq D hn ht.le (A n)
      rw [tendsto_congr' e]
      exact ⟨zero_transfer (hc.mono fun _ h => law_controls _ h.2),
        zero_transfer (hc.mono fun _ h => law_controls _ h.1)⟩
    rw [move M hc, move (M.quotient r) (C := C') (by rw [M.quotient_eq]; exact hc'), M.quotient_eq]
    exact hm

end contiguity
end VisiblePartition

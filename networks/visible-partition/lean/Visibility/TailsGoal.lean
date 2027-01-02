module
public import Visibility.TailsLayers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The stability of the one point posteriors under a second layer of marks. If the
information per mark is almost the same in a thin layer and in a much thicker one,
a further thin layer moves the posteriors by little. For `SBM.stable_layers` the
thickness of the first layer is chosen among finitely many scales. -/

set_option linter.unusedSectionVars false

namespace Tails
open Pin Real Side MarkFlow

theorem scale_choice {a : ℕ → ℝ} {c κ : ℝ} {K : ℕ} (h₀ : 0 ≤ a K) (h₁ : a 0 ≤ c)
    (hK : c < K*κ) : ∃ k < K, a k-a (k+1) ≤ κ := by
  by_contra! h
  have hs := Finset.sum_le_sum fun k (hk : k ∈ Finset.range K) =>
    (h k (Finset.mem_range.mp hk)).le
  rw [Finset.sum_range_sub',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith

theorem layer_budget {θ ρ s c C r n z v u Gv Gz : ℝ} (hθ : 0 < θ) (hn : 0 < n) (hv : 0 < v)
    (hz₀ : 0 < z) (hρ₁ : ρ ≤ 1) (hz : z ≤ v*ρ) (hrz : r ≤ z) (huz : u ≤ z) (hs : 0 < s)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hG : Gv/v-Gz/z ≤ θ/16*n) (h₁ : 6*ρ ≤ θ/8)
    (h₂ : (16*C+8)*s ≤ θ*r/8) (h₃ : 20*(c/s) ≤ θ*r/8) :
    2*(z/v*(2*Gv+2*(z*n)+u*n+4*slack (n*C) (c*n) s)-2*Gz+
      2*(2*slack (n*C) (c*n) s+slack (n*2) (c*n) s)) < z*θ*n := by
  have e₂ : slack (n*C) (c*n) s = n*(C*s+c/s) := by unfold slack; ring
  have e₃ : slack (n*2) (c*n) s = n*(2*s+c/s) := by unfold slack; ring
  have hσ : 0 ≤ C*s+c/s := add_nonneg (mul_nonneg hC hs.le) (div_nonneg hc hs.le)
  have hq : 0 ≤ z/v := div_nonneg hz₀.le hv.le
  have hq₁ : z/v ≤ ρ := (div_le_iff₀ hv).mpr (by linarith [mul_comm v ρ])
  have f₁ : z/v*Gv-Gz ≤ z*(θ/16*n) := by
    have h := mul_le_mul_of_nonneg_left hG hz₀.le
    have e : z*(Gv/v-Gz/z) = z/v*Gv-Gz := by field_simp
    rwa [e] at h
  have f₂ : z/v*(2*(z*n)+u*n) ≤ ρ*(3*(z*n)) := by
    have h := mul_le_mul_of_nonneg_right huz hn.le
    exact (mul_le_mul_of_nonneg_left (by linarith) hq).trans
      (mul_le_mul_of_nonneg_right hq₁ (by positivity))
  have f₃ : z/v*(4*(n*(C*s+c/s))) ≤ 4*(n*(C*s+c/s)) :=
    mul_le_of_le_one_left (by positivity) (hq₁.trans hρ₁)
  have f₄ : θ*r*n ≤ θ*z*n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrz hθ.le) hn.le
  have f₅ := mul_le_mul_of_nonneg_right h₁ (mul_pos hz₀ hn).le
  have f₆ := mul_le_mul_of_nonneg_right (add_le_add h₂ h₃) hn.le
  have f₇ : 0 < θ*z*n := by positivity
  rw [e₂,e₃]
  calc
    _ = 4*(z/v*Gv-Gz)+2*(z/v*(2*(z*n)+u*n))+2*(z/v*(4*(n*(C*s+c/s))))+
        (8*(C*s+c/s)+8*s+4*(c/s))*n := by ring
    _ ≤ 4*(z*(θ/16*n))+2*(ρ*(3*(z*n)))+2*(4*(n*(C*s+c/s)))+
        (8*(C*s+c/s)+8*s+4*(c/s))*n := by linarith
    _ < _ := by linarith

end Tails

namespace SBM
open Real MarkFlow Tails Side Pin
universe u v w

section gains
variable {L : Type u} {C : Type w} [Fintype L] [Fintype C] [Nonempty C] [DecidableEq C]
  (φ : L → C) {n : ℕ} (M : SBM L) {Y : Type v} [Fintype Y] (W : Side L Y) {t b : ℝ}
  (sm : Binary.Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)

/-- What one thin layer adds to the relative entropy. -/
def layerGain {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) : ℝ :=
  condition (W.data M sm hu).kernel ((thin φ hz).column n).info (M.iid n)

theorem gain_bounds {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    M.layerGain φ W sm hu hz ∈ Set.Icc 0 (z*n) :=
  ⟨expect_nonneg _ fun _ => Side.info_pos _ _,
    (expect_mono _ fun _ => thin_upper φ hz _).trans_eq (expect_const _ _)⟩

theorem gain_price {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (W.append (thin φ hz)).graphPrice M t (M.iid n)-W.graphPrice M t (M.iid n) =
      M.layerGain φ W sm hu hz := by
  rw [(W.append (thin φ hz)).data_price M sm hu,W.data_price M sm hu,
    ← (W.layer M (thin φ hz) sm hu).info_eq,append_info,add_sub_cancel_left]
  rfl

end gains

section tail
variable {L : Type u} {C : Type w} [Fintype L] [Nonempty L] [Fintype C] [Nonempty C] [DecidableEq C]

/-- A further thin layer moves the posteriors by little, outside an event of
exponentially small probability, if the information per mark of the layer before
it is almost that of a much thicker layer. -/
theorem thin_tail (M : SBM L) (φ : L → C) {T D ε r : ℝ} (hT : 0 < T) (hD : 1 ≤ D) (hε : 0 < ε)
    (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y),
        (∀ a b y, (W.kernel a).weight y ≤ D*(W.kernel b).weight y) →
      ∀ {v z u : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
        (hu : u ∈ Set.Ioo (0:ℝ) 1), r ≤ z → u ≤ z →
        z ≤ v*min (1/2) (MarkFlow.scale C^2/4*ε/48) →
        ((W.append (thin φ hv)).graphPrice M t (M.iid n)-W.graphPrice M t (M.iid n))/v-
          ((W.append (thin φ hz)).graphPrice M t (M.iid n)-W.graphPrice M t (M.iid n))/z ≤
            MarkFlow.scale C^2/4*ε/16*n →
        (W.append (thin φ hz)).fullEval M (n := n) t (fun P =>
          Pin.condition ((thin φ hu).column n).kernel
            (hit fun Q => ε*n < far φ Q (fun _ => P)) P) ≤ Real.exp (-(c*n)) := by
  obtain ⟨d₀,b,hd₀,hb,hw₀⟩ := M.two_sided_bound
  let d := min d₀ 1
  have hd : 0 < d := lt_min hd₀ one_pos
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hM (a i) : M.kernel a i ∈ Set.Icc d b := ⟨(min_le_left _ _).trans (hw₀ a i).1,(hw₀ a i).2⟩
  have hub (a i) := (hM a i).2
  let D' := log D+3
  have hlog : 0 ≤ log D := log_nonneg hD
  have hD' : 0 < D' := by unfold D'; linarith
  let N := noiseRate T b d D'
  let δ := noiseRange b d D'
  have hwd := GraphKL.width_pos hd hb₀
  have hN : 0 ≤ N := by unfold N noiseRate expRate; positivity
  have hδ : 0 < δ := by unfold δ noiseRange; positivity
  have hsc := MarkFlow.scale_pos C
  let θ := MarkFlow.scale C^2/4*ε
  have hθ : 0 < θ := by unfold θ; positivity
  let ρ := min (1/2) (θ/48)
  have hρ₁ : ρ ≤ 1/2 := min_le_left _ _
  have hρ₂ : ρ ≤ θ/48 := min_le_right _ _
  let s := min δ (θ*r/(8*(16*N+8)))
  have hs : 0 < s := lt_min hδ (by positivity)
  have hs₁ : s ≤ δ := min_le_left _ _
  have hs₂ : (16*N+8)*s ≤ θ*r/8 := by
    have : s ≤ θ*r/(8*(16*N+8)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let c := θ*s*r/160
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : 20*(c/s) ≤ θ*r/8 := by
    have : c/s = θ*r/160 := by unfold c; field_simp
    rw [this]
    linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [small_eventually hT hb] with n hn _ t ht Y _ W hW v z u hv hz hu hrz huz hzv hgap
  have hn₀ := hn.1
  have sm : Binary.Small (t/n) b :=
    hn.2.reduce (div_pos ht.1 hn₀) (div_le_div_of_nonneg_right ht.2 hn₀.le)
  rw [M.gain_price φ W sm hub hv,M.gain_price φ W sm hub hz] at hgap
  let P := M.iid n
  let a₀ : L := Classical.arbitrary L
  let R := rebase W a₀
  have hR : ∀ a y, |R.direct a y| ≤ log D := rebase_direct W a₀ hD hW
  let A := R.data M sm hub
  let Tz := (thin φ hz).column n
  let Tu := (thin φ hu).column n
  let Tv := (thin φ hv).column n
  have hrate : n*noiseRate t b d D' ≤ n*N :=
    mul_le_mul_of_nonneg_left (rate_mono ht.1.le ht.2 hb₀ hd hD'.le) hn₀.le
  have light {Y' : Type (max v w)} [Fintype Y'] (V : Side L Y')
      (hV : ∀ a y, |V.direct a y| ≤ D') : Light P (V.data M sm hub) (n*N) δ :=
    (V.data_light M hn₀ hd hd₁ sm hM hD' hV).mono hrate le_rfl
  have q₁ := append_direct R (thin φ hz) hR (thin_direct φ hz)
  have q₂ := append_direct _ (thin φ hu) q₁ (thin_direct φ hu)
  have q₃ := append_direct _ (thin φ hv) q₂ (thin_direct φ hv)
  have q₄ := append_direct _ (thin φ hv) q₁ (thin_direct φ hv)
  have i₁ := R.layer M (thin φ hz) sm hub
  have i₂ := (i₁.prod (Iso.refl Tu)).trans ((R.append (thin φ hz)).layer M (thin φ hu) sm hub)
  have i₃ := (i₂.prod (Iso.refl Tv)).trans
    (((R.append (thin φ hz)).append (thin φ hu)).layer M (thin φ hv) sm hub)
  have i₄ := (i₁.prod (Iso.refl Tv)).trans ((R.append (thin φ hz)).layer M (thin φ hv) sm hub)
  have l₀ : Light P A (n*N) δ := (R.data_light M hn₀ hd hd₁ sm hM hD'
    fun a y => (hR a y).trans (by unfold D'; linarith)).mono hrate le_rfl
  have l₁ : Light P (A.append Tz) (n*N) δ :=
    (light _ fun a y => (q₁ a y).trans (by unfold D'; linarith)).iso i₁
  have l₂ : Light P ((A.append Tz).append Tu) (n*N) δ :=
    (light _ fun a y => (q₂ a y).trans (by unfold D'; linarith)).iso i₂
  have l₃ : Light P (((A.append Tz).append Tu).append Tv) (n*N) δ :=
    (light _ fun a y => (q₃ a y).trans (by unfold D'; linarith)).iso i₃
  have l₄ : Light P ((A.append Tz).append Tv) (n*N) δ :=
    (light _ fun a y => (q₄ a y).trans (by unfold D'; linarith)).iso i₄
  let B := A.append Tz
  let E := B.append Tu
  let O := P.output E.kernel
  let g := fun w => hit (fun Q => ε*n < far φ Q fun _ => P.posterior B.kernel w.1)
    (P.posterior E.kernel w)
  have hg (w) : g w ∈ Set.Icc (0:ℝ) 1 := hit_mem _ _
  have hmass : (W.append (thin φ hz)).fullEval M (n := n) t (fun P =>
      Pin.condition ((thin φ hu).column n).kernel (hit fun Q => ε*n < far φ Q fun _ => P) P) =
      O.expect g := by
    rw [(W.append (thin φ hz)).data_graph M sm hub,
      ← (W.layer M (thin φ hz) sm hub).condition_eq]
    refine Eq.trans ?_ (split_expect B Tu P g).symm
    refine expect_congr _ fun w => expect_congr _ fun e => ?_
    change _ = hit (fun Q => ε*n < far φ Q fun _ => P.posterior B.kernel w)
      (P.posterior E.kernel (w,e))
    rw [show P.posterior E.kernel (w,e) = (P.posterior B.kernel w).posterior Tu.kernel e from
      B.split_post Tu P (w,e)]
    rfl
  rw [hmass]
  by_contra! hlt
  have hm : 0 < O.expect g := (exp_pos _).trans hlt
  have key := layers_gap φ A Tu hz hv (P := P) (N := n*N) (δ := δ) (η := c*n) (s := s) (g := g)
    hg hlt.le l₀ l₁ l₂ l₃ l₄ hs hs₁ (thin_upper φ hu)
  have low : ε*n*O.expect g ≤ O.expect (fun w => g w*far φ (P.posterior E.kernel w)
      fun _ => P.posterior B.kernel w.1) := by
    rw [← expect_mul_left]
    refine expect_mono _ fun w => ?_
    change ε*n*hit (fun Q => ε*n < far φ Q fun _ => P.posterior B.kernel w.1)
      (P.posterior E.kernel w) ≤ hit (fun Q => ε*n < far φ Q fun _ => P.posterior B.kernel w.1)
        (P.posterior E.kernel w)*_
    unfold hit
    split
    · rename_i hx
      linarith
    · simp
  have key' := (mul_le_mul_of_nonneg_left low (mul_nonneg hz.1.le
    (by positivity : 0 ≤ MarkFlow.scale C^2/4))).trans key
  have bud := layer_budget (θ := θ) (ρ := ρ) (s := s) (c := c) (C := N) (r := r) (n := n)
    (z := z) (v := v) (u := u) (Gv := M.layerGain φ W sm hub hv)
    (Gz := M.layerGain φ W sm hub hz) hθ hn₀ hv.1 hz.1 (hρ₁.trans (by norm_num)) hzv hrz huz hs
    hN hc.le hgap (by linarith) hs₂ hc₂
  have bud' := mul_lt_mul_of_pos_left bud hm
  have e₁ : z*(MarkFlow.scale C^2/4)*(ε*n*O.expect g) = O.expect g*(z*θ*n) := by
    unfold θ
    ring
  rw [e₁] at key'
  exact (key'.trans_lt bud').false

end tail

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

theorem moved_far {n : ℕ} (hn : 0 < (n:ℝ)) (P Q : FiniteLaw (Labels n L)) (ε : ℝ) :
    ε < moved P Q ↔ ε*n < far id Q (fun _ => P) := by
  have h : far id Q (fun _ => P) = n*moved P Q := by
    rw [moved,mul_div_cancel₀ _ hn.ne']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => sub_sq_comm _ _
  rw [h,mul_comm ε]
  exact (mul_lt_mul_iff_right₀ hn).symm

/-- A second thin layer of marks moves the one point posteriors by little,
outside an event of exponentially small probability. -/
theorem stable_layers (M : SBM L) : StableLayers.{u,v} M := by
  intro T D ε w hT hD hε hw
  have hsc := MarkFlow.scale_pos L
  let θ := MarkFlow.scale L^2/4*ε
  have hθ : 0 < θ := by unfold θ; positivity
  let κ := θ/32
  have hκ : 0 < κ := by unfold κ; positivity
  let ρ := min (1/2) (θ/48)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₁ : ρ ≤ 1/2 := min_le_left _ _
  obtain ⟨K,hK⟩ := exists_nat_gt (1/κ)
  rw [div_lt_iff₀ hκ] at hK
  let ζ := fun k : ℕ => w*ρ^k
  have hζ (k : ℕ) : 0 < ζ k := mul_pos hw.1 (pow_pos hρ k)
  have hζw (k : ℕ) : ζ k ≤ w :=
    mul_le_of_le_one_right hw.1.le (pow_le_one₀ hρ.le (hρ₁.trans (by norm_num)))
  have hζi (k : ℕ) : ζ k ∈ Set.Ioo (0:ℝ) 1 := ⟨hζ k,(hζw k).trans_lt hw.2⟩
  have hζs (k : ℕ) : ζ (k+1) = ζ k*ρ := by unfold ζ; rw [pow_succ]; ring
  have hζK {k : ℕ} (hk : k ≤ K) : ζ K ≤ ζ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le (hρ₁.trans (by norm_num)) hk) hw.1.le
  let r := ζ K
  have hr : 0 < r := hζ K
  let h := θ*r/192
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨c,hc,ht'⟩ := thin_tail.{u,v} M id hT hD hε hr
  obtain ⟨_,b,_,hb,hw₀⟩ := M.two_sided_bound
  have hub (a i) := (hw₀ a i).2
  refine ⟨(Finset.range K).image fun k => ζ (k+1),h,c,?_,hh,hc,?_⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨hζ _,?_⟩
    change ζ (k+1) < w
    rw [hζs]
    have := mul_le_mul (hζw k) hρ₁ hρ.le hw.1.le
    linarith [hw.1]
  filter_upwards [small_eventually hT hb,ht'] with n hn tail _ t₀ ht₀ Y₀ _ W₀ _
  have hn₀ := hn.1
  have small {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : Binary.Small (t/n) b :=
    hn.2.reduce (div_pos ht.1 hn₀) (div_le_div_of_nonneg_right ht.2 hn₀.le)
  have sm₀ := small ht₀
  let H := fun k => M.layerGain id W₀ sm₀ hub (hζi k)
  obtain ⟨k,hk,hk'⟩ := scale_choice (a := fun k => H k/(ζ k*n)) (c := 1) (κ := κ) (K := K)
    (div_nonneg (M.gain_bounds id W₀ sm₀ hub _).1 (mul_nonneg (hζ _).le hn₀.le))
    ((div_le_one (mul_pos (hζ 0) hn₀)).mpr (M.gain_bounds id W₀ sm₀ hub _).2) hK
  refine ⟨ζ (k+1),Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk),?_⟩
  intro t ht Y _ W hW hprice u hu hz huz
  have sm := small ht
  have hv := hζi k
  let p := W.graphPrice M t (M.iid n)
  let p₀ := W₀.graphPrice M t₀ (M.iid n)
  have near {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hvw : v ≤ w) :
      |M.layerGain id W sm hub hv-M.layerGain id W₀ sm₀ hub hv| ≤ 3*h*n := by
    have hp : min w h ∈ Set.Ioo (0:ℝ) 1 := ⟨lt_min hw.1 hh,(min_le_left _ _).trans_lt hw.2⟩
    have e₁ {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
        (W.append (gate noisy hv)).graphPrice M t (M.iid n) =
          p+M.layerGain id W sm hub hv := by
      rw [← M.gain_price id W sm hub hv]
      exact (add_sub_cancel _ _).symm
    have e₂ {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) :
        (W₀.append (gate noisy hv)).graphPrice M t₀ (M.iid n) =
          p₀+M.layerGain id W₀ sm₀ hub hv := by
      rw [← M.gain_price id W₀ sm₀ hub hv]
      exact (add_sub_cancel _ _).symm
    have h₁ := hprice v hv hvw
    have h₂ := hprice (min w h) hp (min_le_left _ _)
    rw [e₁,e₂,abs_le] at h₁ h₂
    have h₃ := M.gain_bounds id W sm hub hp
    have h₄ := M.gain_bounds id W₀ sm₀ hub hp
    have h₅ : min w h*n ≤ h*n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀.le
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  have hgap : M.layerGain id W sm hub hv/ζ k-M.layerGain id W sm hub hz/ζ (k+1) ≤ θ/16*n := by
    have a₁ := div_le_div_of_nonneg_right (abs_le.mp (near hv (hζw k))).2 (hζ k).le
    have a₂ := div_le_div_of_nonneg_right (abs_le.mp (near hz (hζw (k+1)))).1 (hζ (k+1)).le
    rw [sub_div] at a₁ a₂
    have a₃ {j : ℕ} (hj : j ≤ K) : 3*h*n/ζ j ≤ θ/64*n := by
      rw [div_le_iff₀ (hζ j)]
      have := mul_le_mul_of_nonneg_left (hζK hj) (by positivity : 0 ≤ θ/64*n)
      unfold h
      change θ/64*n*r ≤ _ at this
      linarith
    have a₄ := mul_le_mul_of_nonneg_right hk' hn₀.le
    have a₅ (j : ℕ) : H j/(ζ j*n)*n = H j/ζ j := by field_simp
    rw [sub_mul,a₅,a₅] at a₄
    have a₆ : 3*h*n/ζ k ≤ θ/64*n := a₃ hk.le
    have a₇ : 3*h*n/ζ (k+1) ≤ θ/64*n := a₃ hk
    rw [neg_div] at a₂
    change M.layerGain id W sm hub hv/ζ k-H k/ζ k ≤ _ at a₁
    change _ ≤ M.layerGain id W sm hub hz/ζ (k+1)-H (k+1)/ζ (k+1) at a₂
    unfold κ at a₄
    linarith
  have fin := tail t ht W hW hv hz hu (hζK hk) huz (hζs k).le (by
    rw [M.gain_price id W sm hub hv,M.gain_price id W sm hub hz]
    exact hgap)
  have he : (fun P : FiniteLaw (Labels n L) => Pin.condition ((gate noisy hu).column n).kernel
      (hit fun Q => ε < moved P Q) P) = fun P => Pin.condition ((thin id hu).column n).kernel
        (hit fun Q => ε*n < far id Q (fun _ => P)) P := by
    funext P
    have hh : (hit fun Q => ε < moved P Q) = hit fun Q => ε*n < far id Q (fun _ => P) := by
      congr 1
      funext Q
      exact propext (moved_far hn₀ P Q ε)
    rw [hh]
    rfl
  rw [he]
  exact fin

end SBM
end Visibility

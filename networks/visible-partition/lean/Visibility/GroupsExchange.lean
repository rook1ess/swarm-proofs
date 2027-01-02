module
public import Visibility.GroupsGrow
public import Visibility.GroupsBounded
public import Visibility.GroupsFinal
public import Visibility.TailsFlat

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The exchange of one slot for density. All constants are chosen here. -/

set_option linter.unusedSectionVars false

namespace Route
open MarkFlow Marks Twin Split Tails ReplicaMetric Pin Astra.Binary
open scoped SBM
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq C] [Nonempty C]

/-- Finitely many conditions on a small number hold together. -/
theorem common_small {Q : ℕ → ℝ → Prop} (K : ℕ)
    (h : ∀ j ≤ K, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc 0 δ₀, Q j δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc 0 δ₀, ∀ j ≤ K, Q j δ := by
  induction K with
  | zero =>
    obtain ⟨δ₀,hδ₀,h₀⟩ := h 0 le_rfl
    exact ⟨δ₀,hδ₀,fun δ hδ j hj => by obtain rfl := Nat.le_zero.mp hj; exact h₀ δ hδ⟩
  | succ K ih =>
    obtain ⟨δ₁,hδ₁,h₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨δ₂,hδ₂,h₂⟩ := h (K+1) le_rfl
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun δ hδ j hj => ?_⟩
    rcases Nat.le_succ_iff.mp hj with hj | rfl
    · exact h₁ δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩ j hj
    · exact h₂ δ ⟨hδ.1,hδ.2.trans (min_le_right _ _)⟩

/-- The largest number of slots below a level. -/
theorem fill {P y θ μ : ℝ} (hμ : 0 < μ) (h : y+θ ≤ P) :
    ∃ k : ℕ, y+θ+k*μ ≤ P ∧ P ≤ y+θ+(k+3)*μ ∧ (∀ m : ℕ, y+θ+m*μ ≤ P → m ≤ k) ∧
      ∀ m : ℕ, P ≤ y+θ+m*μ → k ≤ m := by
  have h₀ : 0 ≤ (P-(y+θ))/μ := div_nonneg (by linarith) hμ.le
  refine ⟨⌊(P-(y+θ))/μ⌋₊,?_,?_,fun m hm => ?_,fun m hm => ?_⟩
  · have := mul_le_mul_of_nonneg_right (Nat.floor_le h₀) hμ.le
    rw [div_mul_cancel₀ _ hμ.ne'] at this
    linarith
  · have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((P-(y+θ))/μ)) hμ
    rw [div_mul_cancel₀ _ hμ.ne'] at this
    linarith
  · exact Nat.le_floor ((le_div_iff₀ hμ).mpr (by linarith))
  · exact Nat.floor_le_of_le ((div_le_iff₀ hμ).mpr (by linarith))

theorem chain_coarser {A : ℕ → Messages L} {n : ℕ} (h : ∀ i < n, Coarser (A i) (A (i+1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : Coarser (A i) (A j) := by
  induction j, hij using Nat.le_induction with
  | base => exact coarser_refl _
  | succ j _ ih => exact coarser_trans (ih (by omega)) (h j (by omega))

section inputs
variable [DecidableEq L] [Nonempty L]

/-- What is proved elsewhere about marks and about the hidden part. -/
structure Inputs (M : SBM L) (π : Grouping L C) : Prop where
  net : (M.quotient π).PairNet
  loss : LittleLoss M
  loss' : LittleLoss (M.flatten π)
  marks : (M.flatten π).MarksLoss.{u,0}
  seeds : Seeds M π
  chains : Chains M π
  hidden : SBM.HiddenGoal.{u,u} M π

variable {M : SBM L} {π : Grouping L C}

set_option maxHeartbeats 1600000 in
/-- One slot can be exchanged for density. -/
theorem exchange (H : Inputs M π) {T s θ l : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hsT : s+θ < T)
    (hl : l ∈ Set.Ioo (0:ℝ) 1) (huniq : ∀ b : M.Domain, M.Maximizes T b.val → b = M.leftLaw T)
    (hcl : ∀ T' ∈ Set.Icc s T, M.Classes π (M.leftLaw T').val) : Exchange M π T s θ l := by
  classical
  have hT : 0 < T := by linarith
  have hmax (t : ℝ) (ht : 0 < t) : M.Maximizes t (M.leftLaw t).val := M.left_max ht
  have hclT := hcl T ⟨by linarith,le_rfl⟩
  have he : M.Equitable π := M.classes_equitable π hT (hmax T hT).1 hclT
  have hmax' (t : ℝ) (ht : t ∈ Set.Icc s T) : (M.flatten π).Maximizes t (M.leftLaw t).val :=
    SBM.flat_max M π (hs.trans_le ht.1) _ (hmax _ (hs.trans_le ht.1)) (hcl t ht)
  -- bounds of the kernels
  obtain ⟨d₁,b₁,hd₁,hb₁,hw₁⟩ := M.two_sided_bound
  obtain ⟨d₂,b₂,hd₂,hb₂,hw₂⟩ := (M.quotient π).two_sided_bound
  let d := min d₁ d₂
  let b := max b₁ b₂
  have hd : 0 < d := lt_min hd₁ hd₂
  have hb : 1 ≤ b := hb₁.trans (le_max_left _ _)
  have hm (a c) : M.kernel a c ∈ Set.Icc d b :=
    ⟨(min_le_left _ _).trans (hw₁ a c).1,(hw₁ a c).2.trans (le_max_left _ _)⟩
  have hw (a c) : (M.quotient π).kernel a c ∈ Set.Icc d b :=
    ⟨(min_le_right _ _).trans (hw₂ a c).1,(hw₂ a c).2.trans (le_max_right _ _)⟩
  have hdb : d ≤ b := by
    have := hm (Classical.arbitrary L) (Classical.arbitrary L)
    exact this.1.trans this.2
  have hm' (a c) : M.kernel a c ≤ b := (hm a c).2
  have hw' (a c) : (M.quotient π).kernel a c ≤ b := (hw a c).2
  have hw'' (a c) : (M.flatten π).kernel a c ≤ b := (hw (π.val a) (π.val c)).2
  -- the share of the store
  have ht₀ : s+θ ∈ Set.Icc s T := ⟨by linarith,hsT.le⟩
  obtain ⟨A₀,hA₀,_,hsep⟩ := H.seeds (t := s+θ) (by linarith) (M.leftLaw (s+θ))
    (hmax _ (by linarith)).1 (hcl _ ht₀)
  obtain ⟨c₀,hc₀,hshare⟩ := store_share (N := M.quotient π) hd hw hθ A₀.pos hsep
  -- the price of density
  have hl₀ := hl.1
  have hl₁ : 0 < 1-l := by linarith [hl.2]
  let κ := min 1 ((1-l)/(2*l))
  have hκ : κ ∈ Set.Ioc (0:ℝ) 1 := ⟨by positivity,min_le_left _ _⟩
  have hκ₀ := hκ.1
  have hκl : (1+κ)*l < 1 := by
    have h₁ : κ*l ≤ (1-l)/(2*l)*l := mul_le_mul_of_nonneg_right (min_le_right _ _) hl₀.le
    have h₂ : (1-l)/(2*l)*l = (1-l)/2 := by field_simp
    linarith
  obtain ⟨εD,δD,hεD,hδD,hdrift⟩ := drift_rate M π hd hdb hm hw hc₀ hκ
  obtain ⟨F,ηF,hηF,hFs,hnet⟩ := H.net εD hεD
  obtain ⟨κs,ρ,hκs,hρ,hst⟩ := SBM.stable_at.{u,0} (M.flatten π) π T (δD/4) hT (by positivity)
  obtain ⟨μ₁,hμ₁,hslot⟩ := slot_point (N := M.quotient π) hd hw (κ := κ/16) (a := c₀*κ/64)
    (by positivity) (by positivity)
  refine ⟨κs/2,by positivity,fun K P hP hP₀ hPK => ?_⟩
  -- the levels
  let t : ℕ → ℝ := fun j => if j ≤ K then P j else T
  have ht₁ (j) (hj : j ≤ K) : t j = P j := ite_eq_left hj
  have ht₂ : t (K+1) = T := ite_eq_right (by omega)
  have htl (j) : s+θ < t j ∧ t j ≤ T := by
    by_cases hj : j ≤ K
    · rw [ht₁ j hj]
      exact ⟨hP₀.trans_le (hP (Nat.zero_le j)),(hP hj).trans hPK⟩
    · have : t j = T := ite_eq_right hj
      rw [this]
      exact ⟨hsT,le_rfl⟩
  have htmem (j) : t j ∈ Set.Icc s T := ⟨by linarith [(htl j).1],(htl j).2⟩
  have htpos (j) : 0 < t j := hs.trans_le (htmem j).1
  have htm (j) : t j ≤ t (j+1) := by
    by_cases hj : j+1 ≤ K
    · rw [ht₁ j (by omega),ht₁ (j+1) hj]
      exact hP (Nat.le_succ j)
    · have : t (j+1) = T := ite_eq_right hj
      rw [this]
      exact (htl j).2
  have hlaw {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ t₂) : M.leftLaw t₁ ≤ M.leftLaw t₂ := by
    rcases h₂.eq_or_lt with h | h
    · rw [h]
    · exact M.left_increasing h₁ h
  let a : ℕ → M.Domain := fun j => M.leftLaw (t j)
  let a' : ℕ → (M.flatten π).Domain := fun j =>
    ⟨(M.leftLaw (t j)).val,(hmax' (t j) (htmem j)).1.1⟩
  have hafix (j) : M.Maximizes (t j) (a j).val := hmax _ (htpos j)
  have hafix' (j) : (M.flatten π).Maximizes (t j) (a' j).val := hmax' _ (htmem j)
  let s' := s+θ/2
  have hs' (j) : s' < t j := by have := (htl j).1; simp only [s']; linarith
  -- the hidden part at the last level
  have hbd : Walk.Bounded M (t (K+1)) (a (K+1)).val := by
    change Walk.Bounded M (t (K+1)) (M.leftLaw (t (K+1))).val
    rw [ht₂]
    exact Walk.unique_bounded M hT (hmax T hT) huniq
  obtain ⟨R,f,εh,hf,hεh,hh⟩ := H.hidden (t (K+1)) s' (a (K+1)) (htpos _) (hs' _) (hafix _).1
    (hcl _ (htmem _)) hbd
  let Φ : Finset C(Msg L,ℝ) := (F.image (pull π) ∪ Finset.univ.image f) ∪
    {costTest (Side.classNoise π)}
  have hΦ₁ (f) (hf : f ∈ F) : pull π f ∈ Φ := Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
  have hΦ₂ (r) : f r ∈ Φ := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  have hΦ₃ : costTest (Side.classNoise π) ∈ Φ :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let ε := min εh (min (κs/4) (ηF/4))
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ εh := min_le_left _ _
  have hε₂ : ε ≤ κs/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ ηF/4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the size of the marks
  obtain ⟨δ₁,hδ₁,hr₁⟩ := common_small (Q := fun j δ => Ready M (t j) θ s' (a j) Φ ε δ) (K+1)
    fun j _ => ready_small H.loss (M.near_unique (htpos j) (hafix j)) (hs' j) hθ Φ hε
  obtain ⟨δ₂,hδ₂,hr₂⟩ := common_small
    (Q := fun j δ => Ready (M.flatten π) (t j) θ s' (a' j) Φ ε δ) (K+1)
    fun j _ => ready_small H.loss' ((M.flatten π).near_unique (htpos j) (hafix' j)) (hs' j) hθ Φ hε
  let δ := min (min δ₁ δ₂) (θ/8)
  have hδ : 0 < δ := by positivity
  have hδ₃ : δ ≤ θ/8 := min_le_right _ _
  have hr₁ := hr₁ δ ⟨hδ,(min_le_left _ _).trans (min_le_left _ _)⟩
  have hr₂ := hr₂ δ ⟨hδ,(min_le_left _ _).trans (min_le_right _ _)⟩
  -- the thin layers
  let g := girth (Side.classNoise π)
  let g' := girth (noisy : Side L L)
  have hg : 0 < g := girth_pos _
  have hg' : 0 < g' := girth_pos _
  let v := min (1/2) (δ/(8*g))
  let w := min (1/2) (δ/(8*g'))
  have hv₀ : 0 < v := by positivity
  have hw₀ : 0 < w := by positivity
  have hv₁ : v ≤ 1/2 := min_le_left _ _
  have hw₁ : w ≤ 1/2 := min_le_left _ _
  have hvg : v*g ≤ δ/8 := by
    have h : v ≤ δ/(8*g) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hwg : w*g' ≤ δ/8 := by
    have h : w ≤ δ/(8*g') := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hv : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hv₀,by linarith⟩
  have hwm : w ∈ Set.Ioo (0:ℝ) 1 := ⟨hw₀,by linarith⟩
  have hρ₀ := hρ.1
  have hz₀ : 0 < v*ρ := by positivity
  have hz₁ : v*ρ ≤ v/2 := by
    have := mul_le_mul_of_nonneg_left hρ.2 hv₀.le
    linarith
  have hz : v*ρ ∈ Set.Ioo (0:ℝ) 1 := ⟨hz₀,by linarith⟩
  have hzg : v*ρ*g ≤ δ/16 := by
    have := mul_le_mul_of_nonneg_right hz₁ hg.le
    linarith
  have thin₁ : Thin (gate (Side.classNoise π) hv) δ := (gate_thin _ hv).mono (by
    change v*g ≤ δ
    linarith)
  have thin₂ : Thin (gate (Side.classNoise π) hz) δ := (gate_thin _ hz).mono (by
    change v*ρ*g ≤ δ
    linarith)
  have thin₃ : Thin ((gate (Side.classNoise π) hz).append (gate (Side.classNoise π) hz)) δ :=
    ((gate_thin _ hz).append (gate_thin _ hz)).mono (by
      change v*ρ*g+v*ρ*g ≤ δ
      linarith)
  have thin₄ : Thin (layers π hz hv hwm) δ :=
    (((((gate_thin _ hz).append (gate_thin _ hz)).append (gate_thin _ hv)).append
      (gate_thin _ hv)).append (gate_thin _ hv)).append (gate_thin _ hwm) |>.mono (by
        change v*ρ*g+v*ρ*g+v*g+v*g+v*g+w*g' ≤ δ
        linarith)
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (1/δ)
  let S : Sizes := ⟨θ,max N₁ (Fintype.card C),v*ρ,hθ,hz⟩
  have hSN : 1/δ ≤ (S.N:ℝ) := hN₁.trans (by exact_mod_cast le_max_left N₁ (Fintype.card C))
  have hSC : ∀ j < Fintype.card C, j ∈ Finset.range (S.N+1) := fun j hj =>
    Finset.mem_range.mpr (by have : Fintype.card C ≤ S.N := le_max_right _ _
                             omega)
  -- the messages
  have hA₀' : Under A₀.ν A₀.w (a 0).val := fun f hf =>
    (hA₀ f hf).trans (hlaw (by linarith) (htl 0).1.le f hf)
  obtain ⟨A,hA₁,hA₂,hA₃⟩ := H.chains (K+1) t a
    (fun i _ => ⟨htpos i,(hafix i).1,hcl _ (htmem i)⟩) (fun i _ => hlaw (htpos i) (htm i)) A₀ hA₀'
    (F.image (pull π) ∪ {gainTest M,gainTest (M.flatten π)}) (min δ (ηF/4)) (by positivity)
  have hgain₁ (j) (hj : j ≤ K+1) : M.pair M.top (a j)-δ ≤ gain M (A j).ν (A j).w := by
    have h := (abs_le.mp ((hA₃ j hj).2.2 (gainTest M) (Finset.mem_union_right _ (by simp)))).1
    rw [pair_test,gain_test]
    have : min δ (ηF/4) ≤ δ := min_le_left _ _
    change Visibility.Star.eval (gainTest M) (a j).val-δ ≤ _
    unfold Visibility.Star.eval
    linarith
  have hgain₂ (j) (hj : j ≤ K+1) : (M.flatten π).pair (M.flatten π).top (a' j)-δ ≤
      gain (M.flatten π) (A j).ν (A j).w := by
    have h := (abs_le.mp ((hA₃ j hj).2.2 (gainTest (M.flatten π))
      (Finset.mem_union_right _ (by simp)))).1
    rw [pair_test,gain_test]
    have : min δ (ηF/4) ≤ δ := min_le_left _ _
    change Visibility.Star.eval (gainTest (M.flatten π)) (a j).val-δ ≤ _
    unfold Visibility.Star.eval
    linarith
  have hpull (j) (hj : j ≤ K+1) (f) (hf : f ∈ F) : Visibility.Star.eval (pull π f) (a j).val+ε ≤
      (A j).ν.expect (fun z => f (joined π ((A j).w z)))+ηF/2 := by
    have h := (abs_le.mp ((hA₃ j hj).2.2 (pull π f)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)))).1
    have : min δ (ηF/4) ≤ ηF/4 := min_le_right _ _
    change -_ ≤ (A j).ν.expect (fun z => f (joined π ((A j).w z)))-
      Visibility.Star.eval (pull π f) (a j).val at h
    linarith
  refine ⟨A,S,min μ₁ δ,rfl,lt_min hμ₁ hδ,fun i hi => hA₂ i (by omega),?_⟩
  intro μ hμ hμ₀ i hi hcalm x hx m hm₁ hm₂ hkept
  have hμ₂ : μ ≤ μ₁ := hμ₀.trans (min_le_left _ _)
  have hμ₃ : μ ≤ δ := hμ₀.trans (min_le_right _ _)
  have hi₁ : i+1 ≤ K+1 := by omega
  have hA₄ := hA₃ (i+1) hi₁
  have hA₅ := hA₃ i (by omega)
  have hA₆ := hA₃ (K+1) le_rfl
  rw [← ht₁ i (by omega)] at hm₁
  rw [← ht₁ (i+1) (by omega)] at hm₂
  have hcalm' : (Side.classNoise π).average (a (i+1)).val-(Side.classNoise π).average (a i).val ≤
      κs/2 := by
    rw [← ht₁ i (by omega),← ht₁ (i+1) (by omega)] at hcalm
    exact hcalm
  -- the networks
  let y := x+2*μ
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hy₀ : 0 < y := by simp only [y]; linarith
  have hys : y ≤ s' := by simp only [y,s']; linarith
  have hyT : y ≤ T := hys.trans (by simp only [s']; linarith)
  have hmμ : y+θ+(m+1:ℕ)*μ ≤ t (i+1) := by
    push_cast
    simp only [y]
    linarith
  have hmμ₀ : 0 ≤ (m:ℝ)*μ := by positivity
  have hyθ : y+θ ≤ t (i+1) := by
    push_cast at hmμ
    linarith
  obtain ⟨k,hk₁,hk₂,hk₃,_⟩ := fill hμ hyθ
  have hk : m+1 ≤ k := hk₃ _ hmμ
  have hlast : t (i+1) ≤ t (K+1) := by rw [ht₂]; exact (htl _).2
  obtain ⟨k',hk₁',hk₂',hk₃',_⟩ := fill hμ (hyθ.trans hlast)
  have hk' : m+1 ≤ k' := hk₃' _ (hmμ.trans hlast)
  obtain ⟨j,hj₁,hj₂,_,hj₄⟩ := fill (P := t i) (y := x) (θ := θ) hμ (by linarith [(htl i).1])
  have hj : j ≤ m := hj₄ m hm₁
  have flat (i) (hi : i ≤ K+1) (k : ℕ) : bare (M.flatten π) S hμ (A i) k = bare M S hμ (A i) k :=
    bare_flat he (hA₃ i hi).2.1 S hμ k
  -- the tails
  have T₁ := upper_tail (hr₁ (i+1) hi₁) (S := S) (hμ := hμ) (π := π) (k := k) (F := F) (η := ηF) rfl
    hA₄.1 (hgain₁ _ hi₁) rfl hSN hμ₃ hy₀ hys hk₁ hk₂ thin₃ hηF
      fun f hf => ⟨hFs f hf,hΦ₁ f hf,hpull _ hi₁ f hf⟩
  have T₂ := upper_tail (hr₂ (i+1) hi₁) (S := S) (hμ := hμ) (π := π) (k := k) (F := F) (η := ηF)
    (flat _ hi₁ k) hA₄.1 (hgain₂ _ hi₁) rfl hSN hμ₃ hy₀ hys hk₁ hk₂ thin₃ hηF
      fun f hf => ⟨hFs f hf,hΦ₁ f hf,hpull _ hi₁ f hf⟩
  have hup : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ q (hq : q ∈ Set.Ioo (0:ℝ) 1), ∀ t', 0 < t' →
      t' ≤ y → (partway M S hμ (A (i+1)) m hq).extra (gate (Side.classNoise π) hv)
        (M.flatten π) t' n ≤ ((Side.classNoise π).average (a (i+1)).val+ε)*v*n := by
    have h := upper_gain (hr₂ (i+1) hi₁) (S := S) (hμ := hμ) (π := π) hk (flat _ hi₁ k)
      hA₄.1 (hgain₂ _ hi₁) rfl hSN hμ₃ hy₀ hys hk₁ hk₂ hv thin₁ hΦ₃ hw''
    filter_upwards [h,SBM.small_eventually hy₀ hb] with n h sm _
    exact h sm.2
  have hlow := lower_gain (hr₂ i (by omega)) (S := S) (hμ := hμ) (π := π) H.marks (htpos i)
    (hafix' i).1 (hA₂ i (by omega)) hj (flat i (by omega) j) hA₅.1 (hgain₂ i (by omega)) rfl hSN
      hμ₃ hδ hx₀ (hx₁.trans (by simp only [s']; linarith)) hj₁ hj₂ (z := v*ρ) hz hΦ₃ hw''
  have T₃ := shift_tail (S := S) (hμ := hμ) (N := M.flatten π) (T := T) (ε := δD) (κ := κs)
    (ρ := ρ) (v := v) (b := b) hst hδD hv rfl hup hlow (by
      change (Side.classNoise π).average (a (i+1)).val+ε-
        ((Side.classNoise π).average (a i).val-ε) ≤ κs
      linarith) hyT
  obtain ⟨B₁,hB₁,hB₁'⟩ := typical_point (S := S) (hμ := hμ) hnet hηF hFs hk hb hy₀ hm' hw' T₁ T₂ T₃
  obtain ⟨B₂,hB₂⟩ := hidden_network (S := S) (hμ := hμ) (hr₁ (K+1) le_rfl) hf hε₁ hh hΦ₂ hΦ₃ he
    hA₆.2.1 hA₆.1 (hgain₁ _ le_rfl) rfl hSN hμ₃ hy₀ hys hk₁' hk₂' hv hwm thin₂ thin₄
  have hB₂' := hidden_point (S := S) (hμ := hμ) (A := A (i+1)) (m := m)
    (chain_coarser hA₂ hi₁ le_rfl) hk' hb hy₀ hm' hw' hB₂
  -- the differential inequality
  let A₁ := max B₁ (S.z/2*B₂)
  have hA₁₀ : 0 ≤ A₁ := hB₁.le.trans (le_max_left _ _)
  obtain ⟨B,_,hD⟩ := hdrift (v*ρ) ⟨hz₀,by linarith⟩ T A₁ hT.le hA₁₀
  have hrn (u w : Msg C) : 0 ≤ rateRef M π (A (i+1)) u w := markRef_nonneg hd hw u w
  obtain ⟨gm,hgm⟩ := coarser_trans hA₁ (chain_coarser hA₂ (Nat.zero_le (i+1)) hi₁)
  have hsh (u w : Msg C) := hshare (A (i+1)).ν (fun z => joined π ((A (i+1)).w z)) gm (A (i+1)).pos
    (joined_coarser hgm) (Finset.range (S.N+1)) hSC u w
  have hsl (u w : Msg C) := hslot (A (i+1)).ν (fun z => joined π ((A (i+1)).w z)) (A (i+1)).pos
    μ hμ hμ₂ u w
  refine one_step (S := S) (hμ := hμ) (κ := κ) (b := b) (y := y) (X := T) (A₁ := A₁) (B := B)
    (ε := εD) (δ := δD) (c₀ := c₀) hl₀ hκ₀ hκl hb hx₀ ?_ hyT hm' hw'
    (fun i' P' Q' => store_paid (S := S) he hA₄.2.1 hμ hsh m i' P' Q')
    (fun hq n i' P' Q' => slot_paid (S := S) he hA₄.2.1 hμ hκ hc₀ hsh hsl hq m i' P' Q')
    ?_ ?_ ?_ hkept
  · have : l*μ < 1*μ := mul_lt_mul_of_pos_right hl.2 hμ
    simp only [y]
    linarith
  · intro n _ ξ q x' q' τ dx dq h₁ h₂ h₃ h₄ sm h₅ h₆ h₇ P' p₁ p₂
    exact hD (rateRef M π (A (i+1))) hrn (Λ := 1/μ) (by positivity) (slot M hμ (A (i+1))) 1
      ((bundle M π S hμ (A (i+1)) m).column n) dx dq h₁ h₂ h₃ h₄ sm h₅ h₆ h₇ P' p₁ p₂
  · filter_upwards [hB₂'] with n hn _ q hq t' h₁ h₂
    exact (hn q hq t' h₁ h₂).trans (le_max_right _ _)
  · filter_upwards [hB₁',SBM.small_eventually hy₀ hb] with n hn sm _ q hq t' h₁ h₂ h₃
    refine (hn q hq t' h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have smt : Small (t'/n) b := sm.2.reduce (div_pos h₁ sm.1)
      (div_le_div_of_nonneg_right h₃ sm.1.le)
    have : 0 ≤ Split.total M π (slot M hμ (A (i+1))) 1 ((bundle M π S hμ (A (i+1)) m).column n) S.z q t'
        (M.iid n) (M.iid n) := by
      refine averaged_nonneg _ _ (fun P Q => twin_nonneg _ _ P Q fun P Q =>
        window_nonneg π hz₀.le (fun P Q => ?_) P Q) _ _
      exact cost_nonneg (M.network smt hm') ((M.flatten π).network smt hw'') P Q
    linarith

end inputs

end Route
end Visibility

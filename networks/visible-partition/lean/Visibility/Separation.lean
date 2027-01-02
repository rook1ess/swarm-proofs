module
public import Visibility.LabelAverages

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

section
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {P : ∀ n, FiniteLaw (Ω n)}
   {X Y : ∀ n, Ω n → ℝ}

def Away (P : ∀ n, FiniteLaw (Ω n)) (X : ∀ n, Ω n → ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ Vanishes P (fun n z => ¬ ε < X n z)

theorem Away.transfer (hx : Away P X)
    (h : Tendsto (fun n => (P n).expect (fun z => |Y n z - X n z|)) atTop (𝓝 0)) :
    Away P Y := by
  obtain ⟨ε,hε,hx'⟩ := hx
  have hε' := half_pos hε
  refine ⟨ε/2,hε',?_⟩
  have ht := Tendsto.add hx' (h.div_const (ε/2))
  rw [zero_div,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => prob_nonneg _ _)
  intro n
  simp only [prob,← expect_div,← expect_add]
  apply expect_mono
  intro z
  by_cases h1 : ε/2 < Y n z
  · have := (hit_mem (fun z => ¬ ε < X n z) z).1
    rw [show hit (fun z => ¬ ε/2 < Y n z) z = 0 by simp [hit,h1]]
    exact add_nonneg this (by positivity)
  by_cases h2 : ε < X n z
  · have he : 1 ≤ |Y n z - X n z| / (ε/2) := by
      rw [le_div_iff₀ hε']
      linarith [neg_le_abs (Y n z - X n z)]
    simpa [hit,h1,h2] using he
  · simpa [hit,h1,h2] using (show 0 ≤ |Y n z - X n z| / (ε/2) by positivity)

theorem away_congr
    (h : Tendsto (fun n => (P n).expect (fun z => |Y n z - X n z|)) atTop (𝓝 0)) :
    Away P Y ↔ Away P X :=
  ⟨fun hy => hy.transfer (by simpa only [abs_sub_comm] using h),fun hx => hx.transfer h⟩

theorem vanishes_neg_iff (P : ∀ n, FiniteLaw (Ω n)) (A : ∀ n, Ω n → Prop) :
    Vanishes P (fun n z => ¬ A n z) ↔
    Tendsto (fun n => prob (P n) (A n)) atTop (𝓝 1) := by
  unfold Vanishes
  simp only [prob_compl]
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  · intro h
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h

theorem vanishes_any {I : Type*} (s : Finset I) {A : I → ∀ n, Ω n → Prop}
    (h : ∀ i ∈ s, Vanishes P (A i)) :
    Vanishes P (fun n z => ∃ i ∈ s, A i n z) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold Vanishes prob hit; simp [expect_const]
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ht := Tendsto.add h1 h2
    rw [zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => prob_nonneg _ _)
    intro n
    simp only [Finset.exists_mem_insert]
    exact prob_union _ _ _

theorem away_all {I : Type*} (s : Finset I) {F : I → ∀ n, Ω n → ℝ}
    (h : ∀ i ∈ s, Away P (F i)) :
    ∃ ε : ℝ, 0 < ε ∧ Vanishes P (fun n z => ∃ i ∈ s, ¬ ε < F i n z) := by
  classical
  by_cases he : s.Nonempty
  · choose e hp hh using h
    let E := fun i => if hi : i ∈ s then e i hi else 1
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image s E he
    refine ⟨E a,by simpa only [E,dite_eq_left ha] using hp a ha,?_⟩
    apply vanishes_any
    intro i hi
    have h' : E a ≤ e i hi := by simpa only [E,dite_eq_left hi] using hm i hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh i hi)
      (fun _ => prob_nonneg _ _)
    exact fun n => prob_mono _ fun z hz he => hz (h'.trans_lt he)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨1,zero_lt_one,by unfold Vanishes prob hit; simp [expect_const]⟩

end

namespace SBM
variable {L C : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (t : ℝ)

def Separates (a b : L) := ∃ x : Algorithm,
  Away (fun n => M.joint n t) (fun n => labelGap a b (x n))

theorem separates_iff (a b : L) : M.Separates t a b ↔ M.High t (M.contrast a b) := by
  let P := fun n => M.joint n t
  have h (x : Algorithm) : Away P (fun n => labelGap a b (x n)) ↔
      ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun n => M.wins t (M.contrast a b) ε (x n)) atTop (𝓝 1) := by
    rw [away_congr (M.gap_lln t a b x)]
    simp only [Away,vanishes_neg_iff,wins]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨ε,hε,h'⟩ := (h x).mp hx
    exact ⟨ε,hε,x,h'⟩
  · rintro ⟨ε,hε,x,hx⟩
    exact ⟨x,(h x).mpr ⟨ε,hε,hx⟩⟩

theorem separation_classes [Fintype C] [DecidableEq C] (π : Grouping L C)
    (h : ∀ f, M.prior.expect f = 0 → (M.High t f ↔ M.Signal π f)) (a b : L) :
    M.Separates t a b ↔ π.val a ≠ π.val b :=
  (M.separates_iff _ _ _).trans ((h _ (M.contrast_zero a b)).trans (M.contrast_signal π a b))

theorem no_separation_twins {a b : L} (hab : M.kernel a = M.kernel b) :
    ¬ M.Separates t a b := by
  let r := Setoid.ker M.kernel
  let q := Quotient.mk r
  have hq : Function.Surjective q := Quotient.mk_surjective
  have : Finite (Quotient r) := Finite.of_surjective q hq
  let _ := Fintype.ofFinite (Quotient r)
  let _ := Classical.decEq (Quotient r)
  let π : Grouping L (Quotient r) := ⟨q,hq⟩
  have hp : M.Twins π := fun _ _ h => Quotient.eq.mp h
  have he : ¬ M.Signal π (M.contrast a b) :=
    fun h => (M.contrast_signal π a b).mp h (Quotient.eq.mpr hab)
  unfold Signal at he
  push Not at he
  intro hs
  exact (M.twins_invisible π hp he t).not_mean _ _ _
    (((M.separates_iff t a b).mp hs).mean _ _ _)

end SBM
end Visibility

module
public import Visibility.ResampleEdges
public import Visibility.ProposalBudget
public import Visibility.ExposeList

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb

theorem rate_box {w d p q : ℝ} (hw : 0 < w) (hw' : 4*w ≤ 1)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hp : p ∈ Set.Icc 0 w)
    (hl : (1-d)*p ≤ q) (hu : q ≤ p + d*w) :
    (1-4*w*d)*((1-d)*p) ≤ q ∧ q ≤ (1-4*w*d)*((1-d)*p) + 4*w*d := by
  have he := sub_nonneg.mpr hd.2
  have hr : 0 ≤ 4*w*d := mul_nonneg (by positivity) hd.1.le
  have ha : (1-d)*p ≤ w := (mul_le_of_le_one_left hp.1 (by linarith [hd.1])).trans hp.2
  constructor
  · exact (mul_le_of_le_one_left (mul_nonneg he hp.1) (by linarith)).trans hl
  · have hb := mul_le_mul_of_nonneg_left (show (1-d)*p ≤ 1/2 by linarith) hr
    linarith only [hu,hb,mul_le_mul_of_nonneg_left hp.2 hd.1.le]

end Perturb

namespace SBM
open Perturb Pin
variable {L : Type*} [Fintype L] (M N : SBM L) {n : ℕ} {s t b d : ℝ}

/-- A componentwise comparison at the effective intensities sB and tB'. -/
structure Nearby (s t b d : ℝ) : Prop where
  prior : ∀ i, (1-d)*M.prior.weight i ≤ N.prior.weight i
  old_le : ∀ i j, s*M.kernel i j ≤ b
  new_le : ∀ i j, t*N.kernel i j ≤ b
  below : ∀ i j, (1-d)*(s*M.kernel i j) ≤ t*N.kernel i j
  above : ∀ i j, t*N.kernel i j ≤ s*M.kernel i j + d*b

def editGraph (s t b d : ℝ) (c : Fin n → Bool) (y : Labels n L) (m : Graph n)
    (x : Labels n L) (g : Graph n) :=
  Perturb.updateLaw (M.rate s x) (N.rate t (replace c y x)) (propose b d c)
    (fun e => 1 - portion d c e) g m

theorem edit_reads (s t b d : ℝ) (c : Fin n → Bool) (y : Labels n L) (m : Graph n) :
    reads (observed m) (M.editGraph N s t b d c y m) := by
  intro x z hx
  funext g
  unfold editGraph Perturb.updateLaw
  apply congrArg toss
  funext e
  by_cases he : m e = true
  · obtain ⟨ha,hb⟩ := endpoints m e he
    simp only [Model.rate,replace,hx _ ha,hx _ hb]
  · simp only [edit,ite_eq_right he]

theorem edit_channel (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hn : 0 < (n:ℝ)) (hn' : 4*(b/n) ≤ 1)
    (h : M.Nearby N s t b d) (c : Fin n → Bool) (y x : Labels n L) (F : Graph n → ℝ) :
    (N.channel t (replace c y x)).expect F =
      (toss (propose b d c)).expect fun m => (M.channel s x).expect fun g =>
        (M.editGraph N s t b d c y m x g).expect F := by
  have hw := div_pos hb hn
  have hp (e) : M.rate s x e ∈ Set.Icc (0:ℝ) (b/n) :=
    ⟨div_nonneg (mul_pos hs (M.positive _ _)).le hn.le,
      div_le_div_of_nonneg_right (h.old_le _ _) hn.le⟩
  have hq (e) : N.rate t (replace c y x) e ∈ Set.Icc (0:ℝ) (b/n) :=
    ⟨div_nonneg (mul_pos ht (N.positive _ _)).le hn.le,
      div_le_div_of_nonneg_right (h.new_le _ _) hn.le⟩
  have hc (e : Edge n) := portion_valid hd c e
  have hu (e : Edge n) :
      (1-propose b d c e)*((1-portion d c e)*M.rate s x e) ≤ N.rate t (replace c y x) e ∧
      N.rate t (replace c y x) e ≤
        (1-propose b d c e)*((1-portion d c e)*M.rate s x e) + propose b d c e := by
    apply rate_box hw hn' (hc e) (hp e)
    all_goals
      by_cases he : (c e.val.1 || c e.val.2) = true
      · simp only [portion,ite_eq_left he]
        linarith [(hp e).1,(hq e).1,(hq e).2]
      have hi : c e.val.1 = false ∧ c e.val.2 = false := by simpa using he
      rw [portion,ite_eq_right he]
      simp only [Model.rate,replace,hi.1,hi.2,Bool.false_eq_true,↓reduceIte]
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h.below _ _) hn.le
    · rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (h.above _ _) hn.le
  have ha (e : Edge n) : 1 - portion d c e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hc e).2,sub_le_self _ (hc e).1.le⟩
  exact edit_mean (fun e => ⟨(hp e).1,(hp e).2.trans (by linarith)⟩)
    (fun e => ⟨(hq e).1,(hq e).2.trans (by linarith)⟩)
    (propose_valid hd hw hn' c) ha (fun e => (hu e).1) (fun e => (hu e).2) F

end SBM
end Visibility

module
public import Visibility.ResampleLabels

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb
variable {n : ℕ} {d b : ℝ}

/-- A vertex whose label has changed needs a complete resampling of all
incident edges. Other edges only require a small fraction of that budget. -/
def portion (d : ℝ) (c : Fin n → Bool) (e : Edge n) : ℝ :=
  if c e.val.1 || c e.val.2 then 1 else d

def propose (b d : ℝ) (c : Fin n → Bool) (e : Edge n) := 4*(b/n)*portion d c e

def observed (g : Graph n) : Finset (Fin n) :=
  let E := Finset.univ.filter (fun e => g e = true)
  E.image (fun e => e.val.1) ∪ E.image (fun e => e.val.2)

theorem endpoints (g : Graph n) (e : Edge n) (hg : g e = true) :
    e.val.1 ∈ observed g ∧ e.val.2 ∈ observed g := by
  have he : e ∈ Finset.univ.filter (fun e => g e = true) := by simp [hg]
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)⟩

theorem size_bound (g : Graph n) :
    ((observed g).card:ℝ) ≤ 2 * ∑ e, bit (g e) := by
  let E := Finset.univ.filter (fun e => g e = true)
  let A := fun e : Edge n => e.val.1
  let B := fun e : Edge n => e.val.2
  have h := (Finset.card_union_le (E.image A) (E.image B)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  simp only [bit,Finset.sum_boole,two_mul]
  exact_mod_cast h

theorem portion_valid (hd : d ∈ Set.Ioc (0:ℝ) 1) (c : Fin n → Bool) (e : Edge n) :
    portion d c e ∈ Set.Ioc (0:ℝ) 1 := by
  unfold portion
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  · exact hd

theorem portion_mean (hd : d ∈ Set.Ioc (0:ℝ) 1) (e : Edge n) :
    (mask d (Fin n)).expect (fun c => portion d c e) ≤ 3*d := by
  have h (c : Fin n → Bool) : portion d c e ≤ d + bit (c e.val.1) + bit (c e.val.2) := by
    unfold portion bit
    cases c e.val.1 <;> cases c e.val.2 <;> norm_num <;> linarith [hd.1]
  refine ((mask d (Fin n)).expect_mono h).trans ?_
  simp only [expect_add,expect_const,bit_mean (show d ∈ Set.Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)]
  linarith

theorem propose_valid (hd : d ∈ Set.Ioc (0:ℝ) 1) (hb : 0 < b/n)
    (hn : 4*(b/n) ≤ 1) (c : Fin n → Bool) (e : Edge n) :
    propose b d c e ∈ Set.Ioc (0:ℝ) 1 := by
  have hu := portion_valid hd c e
  exact ⟨mul_pos (by positivity) hu.1,(mul_le_of_le_one_right (by positivity) hu.2).trans hn⟩

theorem observed_mean (hd : d ∈ Set.Ioc (0:ℝ) 1) (hb : 0 < b) (hn : 0 < (n:ℝ))
    (hs : 4*(b/n) ≤ 1) :
    (mask d (Fin n)).expect (fun c => (toss (propose b d c)).expect
      (fun g => ((observed g).card:ℝ))) ≤ 24*b*d*n := by
  have h (c : Fin n → Bool) : (toss (propose b d c)).expect (fun g => ((observed g).card:ℝ))
      ≤ 2 * ∑ e, propose b d c e := by
    apply ((toss (propose b d c)).expect_mono size_bound).trans
    rw [expect_mul_left,expect_sum]
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    have hp := propose_valid hd (div_pos hb hn) hs c e
    rw [toss,one _ e bit,coin_mean ⟨hp.1.le,hp.2⟩]
    simp [bit]
  apply ((mask d (Fin n)).expect_mono h).trans
  simp only [expect_mul_left,expect_sum,propose]
  have hu := Finset.sum_le_card_nsmul (Finset.univ : Finset (Edge n))
    (fun e => 4*(b/n)*(mask d (Fin n)).expect (fun c => portion d c e))
    (4*(b/n)*(3*d)) (fun e _ => mul_le_mul_of_nonneg_left (portion_mean hd e) (by positivity))
  rw [Finset.card_univ,nsmul_eq_mul] at hu
  have hd' := hd.1
  apply (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right (edge_count n)
    (by positivity))) (show (0:ℝ) ≤ 2 by norm_num)).trans
  field_simp
  ring_nf
  exact le_rfl

end Perturb
end Visibility

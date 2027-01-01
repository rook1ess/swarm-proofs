module
public import Swarm.Finite

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} {L : Finset ℝ} {p q : Law ι}

structure Third (L : Finset ℝ) (p q : Law ι) : Prop where
  sub : ∀ e, ∀ h ∈ L, 0 ≤ q e h ∧ q e h ≤ p e h
  mass : ∀ e, ∑ h ∈ L, q e h = 1/3

def signed (p q : Law ι) (e : ι × ι) (h : ℝ) := 10 * q e h - 3 * p e h

theorem lower_add (p : Law ι) (L : Finset ℝ) (e : ι × ι) (s : ℝ) :
    (∑ h ∈ L, if h ≤ s then p e h else 0) + tail L p s e = ∑ h ∈ L, p e h := by
  unfold tail
  rw [← sum_add_distrib]
  exact sum_congr rfl fun h _ => by split_ifs <;> grind

theorem top_third (hp : Feasible L p) :
    ∃ q, Third L p q ∧ ∀ e s, (∑ h ∈ L, if h ≤ s then signed p q e h else 0) =
      bias (1 - tail L p s e) := by
  have mono : ∀ a b : ℝ, a ≤ b →
      0 ≤ max (b-2/3) 0 - max (a-2/3) 0 ∧ max (b-2/3) 0 - max (a-2/3) 0 ≤ b-a := by
    intro a b hab
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  choose q hs hm hc using fun e => split_mass (fun v => max (v-2/3) 0) (by norm_num)
    mono (p e) (hp.nn e)
  refine ⟨q,⟨hs,fun e => by rw [hm,hp.prob]; norm_num⟩,?_⟩
  intro e s
  have he : 1 - tail L p s e = ∑ h ∈ L, if h ≤ s then p e h else 0 :=
    sub_eq_iff_eq_add.mpr ((hp.prob e).symm.trans (lower_add p L e s).symm)
  rw [he,bias,← hc e s,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun h _ => by unfold signed; split <;> ring

theorem bottom_third (hp : Feasible L p) :
    ∃ q, Third L p q ∧ ∀ e t, (∑ h ∈ L, if t < h then signed p q e h else 0) =
      bias (tail L p t e) := by
  have mono : ∀ a b : ℝ, a ≤ b →
      0 ≤ min b (1/3) - min a (1/3) ∧ min b (1/3) - min a (1/3) ≤ b-a := by
    intro a b hab
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  choose q hs hm hc using fun e => split_mass (fun v => min v (1/3)) (by norm_num)
    mono (p e) (hp.nn e)
  have m (e) : ∑ h ∈ L, q e h = 1/3 := by rw [hm,hp.prob]; norm_num
  refine ⟨q,⟨hs,m⟩,?_⟩
  intro e t
  have eq : tail L q t e = max (tail L p t e - 2/3) 0 := by
    have h := lower_add q L e t
    have k := lower_add p L e t
    rw [m,hc,min_def] at h
    rw [hp.prob] at k
    rw [max_def]
    split at h <;> split <;> linarith
  rw [bias,← eq]
  unfold tail
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun h _ => by unfold signed; split <;> ring

variable [Fintype ι] [DecidableEq ι] {f : ℝ → Forest ι} {U : Mat ι}

/-- Equation (9), positive part. -/
theorem nine_pos (hp : Feasible L p) (hL : L.Nonempty)
    (l : Layers (tail L p) L f) (c : Cut L f U) :
    ∃ q, Third L p q ∧
      (∑ e, ∑ h ∈ L, signed p q e h * max (U e - h) 0 ^ 2) ≤ 0 := by
  obtain ⟨q,ht,hq⟩ := top_third hp
  refine ⟨q,ht,?_⟩
  let I : Finset ((ι × ι) × ℝ) := univ ×ˢ L
  have h := square_lift I Prod.snd (fun i => U i.1)
    (fun i => signed p q i.1 i.2) hL (fun _ hi => (mem_product.mp hi).2)
    (fun _ _ => c.mem _) (by
      intro s hs t ht' hst
      rw [show I = univ ×ˢ L from rfl, sum_product]
      refine le_trans (sum_le_sum fun e _ => ?_) (seven hp l c hs ht' hst)
      by_cases he : t < U e
      · simp only [he,and_true,↓reduceIte,hq,le_refl]
      · simp [he])
  rwa [show I = univ ×ˢ L from rfl, sum_product] at h

/-- Equation (9), negative part. -/
theorem nine_neg (hp : Feasible L p) (hL : L.Nonempty)
    (l : Layers (tail L p) L f) (c : Cut L f U) :
    ∃ q, Third L p q ∧
      (∑ e, ∑ h ∈ L, signed p q e h * max (h - U e) 0 ^ 2) ≤ 0 := by
  obtain ⟨q,ht,hq⟩ := bottom_third hp
  refine ⟨q,ht,?_⟩
  let I : Finset ((ι × ι) × ℝ) := univ ×ˢ L
  have h := square_lift I (fun i => U i.1) Prod.snd
    (fun i => signed p q i.1 i.2) hL (fun _ _ => c.mem _)
    (fun _ hi => (mem_product.mp hi).2) (by
      intro s hs t ht' hst
      rw [show I = univ ×ˢ L from rfl, sum_product]
      refine le_trans (sum_le_sum fun e _ => ?_) (eight hp l c hs ht' hst)
      by_cases he : U e ≤ s
      · simp only [he,true_and,↓reduceIte,hq,le_refl]
      · simp [he])
  rwa [show I = univ ×ˢ L from rfl, sum_product] at h

#print axioms nine_pos
#print axioms nine_neg
end Fit
end
end

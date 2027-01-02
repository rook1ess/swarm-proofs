module

public import Astra.ParallelObs

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function Binary

variable {L : Type} [Fintype L] {n : ℕ} (M : Model L) (i : Fin n)

def Model.bulk (t : ℝ) (x : Labels n L) : FiniteLaw (BulkGraph i) :=
  trial (fun e => M.weights n x e.val) (t/n)
def Model.star (t : ℝ) (x : Labels n L) :=
  trial (padStar i (M.weights n x)) (t/n)

theorem Model.bulk_ignores : ∀ t, Ignores i (M.bulk i t) := by
  intro t x a
  have he : (fun e : Away i => M.weights n (update x i a) e.val) =
      fun e : Away i => M.weights n x e.val := by
    ext e
    rw [weights,weights,update_of_ne e.property.1,update_of_ne e.property.2]
  rw [bulk,bulk,he]

theorem Model.after_split (t : ℝ) (p : FiniteLaw (Labels n L)) (F : FiniteLaw (Labels n L) → ℝ) :
    p.after (M.channel t) F = p.after (M.bulk i t) (fun r => r.after (M.star i t) F) := by
  rw [← after_parallel,← p.after_irrelevant (M.channel t) (coin (t/n)) F]
  apply after_reindex _ _ _ F (splitGraph i)
  intro x g
  rw [M.channel_eq]
  exact trial_split i (M.weights n x) (t/n) g

namespace Sym
variable [Nontrivial L] [DecidableEq L] (S : Sym L) {t : ℝ} (s : Small (t/n) S.upper)
    (x : Labels n L) {Y : Type} [Fintype Y] (H : L → FiniteLaw Y)

include s in
theorem blank_coin (a : L) (b : Bool) :
    (uniform L).expect (fun c => (coin (t/n*S.model.kernel c a)).weight b) =
    (coin (t/n)).weight b := by
  have hv (c) : t/n*S.model.kernel c a ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨mul_pos s.pos (S.model.positive _ _),(s.bound (S.model_limits c a).2).trans_lt
      (by norm_num)⟩
  have he : (uniform L).expect (fun c => S.model.kernel c a) = 1 := by
    change (uniform L).expect (fun c => 1+S.r*C c a) = _
    rw [expect_add,expect_mul_left,expect_const,C_mean_rev,mul_zero,add_zero]
  have hp c := clip_eq (hv c).1.le (hv c).2.le
  cases b <;> simp only [coin,hp,clip_eq s.domain.1.le s.domain.2.le,
    Bool.false_eq_true,↓reduceIte,expect_sub,expect_const,expect_mul_left,he,mul_one]

include s in
theorem refresh_trial (y : Obs (Fin n)) :
    (uniform L).expect (fun c =>
      (trial (S.starWeights (x i) (update x i c)) (t/n)).weight y) =
      (S.model.star i t x).weight y := by
  let g j := (coin (t/n*padStar i (S.model.weights n x) j)).weight (y j)
  let d := ∏ j ∈ Finset.univ.erase i, g j
  have he c : (trial (S.starWeights (x i) (update x i c)) (t/n)).weight y =
      d*(coin (t/n*S.model.kernel c (x i))).weight (y i) := by
    simp only [trial,pi]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      simp only [g,starWeights,update_of_ne hn,S.model.padWeight,hn,↓reduceIte]
    · rw [starWeights,update_self]
  simp_rw [he]
  rw [expect_mul_left,S.blank_coin s]
  change _ = ∏ j, g j
  rw [← Finset.prod_erase_mul _ g (Finset.mem_univ i)]
  have hg : g i = (coin (t/n)).weight (y i) := by simp [g,S.model.padWeight]
  rw [hg]

include s in
theorem fresh_exact :
    S.freshStar i H t = parallelObs (fun x => H (x i)) (S.model.star i t) := by
  funext x
  apply ext_weight
  rintro ⟨y,g⟩
  change (uniform L).expect (fun a => (H (x i)).weight y *
      (trial (S.starWeights (x i) (update x i a)) (t/n)).weight g) = _
  rw [expect_mul_left,S.refresh_trial i s]
  rfl

end Sym
end Astra

module
public import Visibility.ReplicaBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {L : Type*} [Fintype L] {n : ℕ}

def overlap (f : L → ℝ) (x z : Labels n L) :=
  |(∑ i, f (x i) * f (z i)) / n|

private def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem polarity_abs (x : ℝ) : |polarity x| = 1 := by
  unfold polarity
  split <;> norm_num

private theorem abs_polarity (x : ℝ) : |x| = polarity x * x := by
  unfold polarity
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  · rename_i h
    rw [abs_of_neg (not_le.mp h),neg_one_mul]

private theorem unnormalised (p : FiniteLaw (Labels n L)) (f : L → ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (p.expect fun x => |(∑ i, w i * f (x i)) / n|)^2 ≤ twice p (overlap f) := by
  by_cases hn : n = 0
  · subst n
    unfold twice overlap
    simp
  have : NeZero n := ⟨hn⟩
  let m := uniform (Fin n)
  let U := fun (x : Labels n L) i => f (x i)
  let a := fun x : Labels n L => polarity (m.expect fun i => w i * U x i)
  let b := fun i => p.expect (fun x => a x * U x i)
  have hm (g : Fin n → ℝ) : m.expect g = (∑ i, g i) / n := by
    rw [show m = uniform (Fin n) from rfl,expect_uniform,Fintype.card_fin]
  have he : (p.expect fun x => |(∑ i, w i * f (x i)) / n|) =
      m.expect (fun i => w i * b i) := by
    have hx (x : Labels n L) : |(∑ i, w i * f (x i)) / n| =
        m.expect (fun i => w i * (a x * U x i)) := by
      rw [abs_polarity, ← hm]
      unfold a U
      rw [← expect_mul_left]
      exact expect_congr _ fun _ => mul_left_comm _ _ _
    simp only [hx]
    rw [swap_expect]
    simp only [expect_mul_left,b]
  rw [he]
  apply (m.expect_mul_sq_le w b).trans
  have hc : m.expect (fun i => w i ^ 2) ≤ 1 := by
    apply le_trans _ (m.expect_const _).le
    exact expect_mono _ fun i => by rw [← sq_abs]; nlinarith [hw i,abs_nonneg (w i)]
  apply (mul_le_of_le_one_left (expect_nonneg _ (fun _ => sq_nonneg _)) hc).trans
  have h2 (i) : b i ^ 2 =
      p.expect (fun x => p.expect (fun z => (a x * a z) * (U x i * U z i))) := by
    have hw' (x z) : (a x*a z)*(U x i*U z i) =
        (a x*U x i)*(a z*U z i) := by ring
    simp only [hw',expect_mul_left,expect_mul_right,sq,b]
  simp only [h2]
  rw [swap_expect]
  apply expect_mono
  intro x
  rw [swap_expect]
  apply expect_mono
  intro z
  rw [expect_mul_left,hm]
  apply (le_abs_self _).trans_eq
  rw [abs_mul,abs_mul]
  simp only [a,polarity_abs,one_mul,overlap,U]

namespace SBM
variable (M : SBM L) (t : ℝ) (f : L → ℝ)

def replicaOverlap (n : ℕ) := replicas (M.iid n) (M.channel t) (overlap f)

theorem replica_nonneg (n : ℕ) : 0 ≤ M.replicaOverlap t f n :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => expect_nonneg _ fun _ => abs_nonneg _

theorem gain_replica (x : Score n) :
    M.gain t f x ^ 2 ≤ M.replicaOverlap t f n := by
  rw [gain,Model.joint,expect_bind,
    ← disintegrate (M.iid n) (M.channel t) (fun y g => correlation f x (y,g))]
  apply (sq_expect_le_expect_sq _ _).trans
  exact expect_mono _ fun g => unnormalised _ f (fun i => (x g i).val) (score_le x g)

theorem replica_gain {B : ℝ} (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) (n : ℕ) :
    ∃ x : Score n, M.replicaOverlap t f n ≤ B * M.gain t f x := by
  have : Nonempty L := M.inhabited
  let p := M.post (n := n) t
  let u := fun g y => (p g).expect (fun z => overlap f z y)
  choose y hy using fun g => (p g).expect_le_max (u g)
  let x : Score n := fun g i => ⟨f (y g i) / B,abs_le.mp (by
    rw [abs_div,abs_of_pos hB,div_le_one hB]; exact hf _)⟩
  refine ⟨x,?_⟩
  rw [gain,Model.joint,expect_bind,
    ← disintegrate (M.iid n) (M.channel t) (fun z g => correlation f x (z,g)),← expect_mul_left]
  apply expect_mono
  intro g
  rw [twice, swap_expect]
  apply (hy g).trans_eq
  rw [← expect_mul_left]
  apply expect_congr
  intro z
  have he : B * (signedSum f x (z,g) / n) = (∑ i, f (z i) * f (y g i)) / n := by
    rw [← mul_div_assoc,signedSum,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      change B * (f (y g i) / B * f (z i)) = _
      field_simp
  rw [overlap,correlation,← he,abs_mul,abs_of_pos hB]

theorem invisible_iff :
    M.Invisible t f ↔ Tendsto (M.replicaOverlap t f) atTop (𝓝 0) := by
  constructor
  · intro hi
    obtain ⟨B,hB,hf⟩ := bounded f
    choose x hx using M.replica_gain t f hB hf
    have he := (hi x).const_mul B
    rw [mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall (M.replica_nonneg t f)) (Eventually.of_forall hx)
  · intro hh x
    have he := hh.sqrt
    rw [Real.sqrt_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => expect_nonneg _ (corr_nonneg _ _))
      (Eventually.of_forall fun n => (le_abs_self _).trans
        ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (M.gain_replica t f (x n)))))

end SBM
end Visibility

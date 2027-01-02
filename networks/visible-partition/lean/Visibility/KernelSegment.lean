module
public import Visibility.DriftBound
public import Visibility.LowDensity
public import Visibility.Twins

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Astra.Binary
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M N : SBM L) (π : Grouping L C) {n : ℕ} {s t r d b : ℝ}

/-- Represent the two models on exactly the same label space. -/
def flatten : SBM L where
  prior := M.prior
  full := M.full
  kernel a b := (M.quotient π).kernel (π.val a) (π.val b)
  positive _ _ := (M.quotient π).positive _ _
  symmetric _ _ := (M.quotient π).symmetric _ _

theorem flatten_law (t : ℝ) (n : ℕ) :
    (M.flatten π).law n t = (M.quotient π).law n t := by
  have hv : push M.prior π.val = M.coarsePrior π := by
    apply weights_ext
    intro c
    apply Finset.sum_congr rfl
    intro a _
    by_cases he : π.val a = c <;> simp [part,he]
  have hw : push (M.iid n) (fun x => π.val ∘ x) = (M.quotient π).iid n := by
    refine (push_product (fun _ : Fin n => M.prior) (fun _ => π.val)).trans ?_
    simp only [hv]
    rfl
  apply weights_ext
  intro g
  rw [Model.law,Model.law,← hw]
  simp only [output,push_mean]
  rfl

def segmentKernel (s : ℝ) (a j : L) :=
  N.kernel a j + s*(M.kernel a j-N.kernel a j)

theorem segment_range (hs : s ∈ Set.Icc (0:ℝ) 1) {a j : L}
    (hm : M.kernel a j ∈ Set.Icc d b) (hn : N.kernel a j ∈ Set.Icc d b) :
    M.segmentKernel N s a j ∈ Set.Icc d b := by
  unfold segmentKernel
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hm.1 hs.1,
      mul_le_mul_of_nonneg_left hn.1 (sub_nonneg.mpr hs.2)]
  · nlinarith [mul_le_mul_of_nonneg_left hm.2 hs.1,
      mul_le_mul_of_nonneg_left hn.2 (sub_nonneg.mpr hs.2)]

def segment (hs : s ∈ Set.Icc (0:ℝ) 1) : SBM L where
  prior := M.prior
  full := M.full
  kernel := M.segmentKernel N s
  positive a j := by
    have hm := M.positive a j
    have hn := N.positive a j
    exact (lt_min hm hn).trans_le (M.segment_range N hs (a := a) (j := j)
      ⟨min_le_left _ _,le_max_left _ (N.kernel a j)⟩ ⟨min_le_right _ _,le_max_right _ _⟩).1
  symmetric a j := by rw [segmentKernel,segmentKernel,M.symmetric a j,N.symmetric a j]

def pairPower (t : ℝ) (n : ℕ) (F : L → L → ℝ) :=
  1/(n:ℝ) * (M.law n t).expect fun g =>
    ∑ e : Edge n, ((M.post t g).expect fun x => F (x e.val.1) (x e.val.2))^2

theorem pair_nonneg (t : ℝ) (n : ℕ) (F : L → L → ℝ) : 0 ≤ M.pairPower t n F :=
  mul_nonneg (by positivity) (expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem scaled_channel (t : ℝ) (n : ℕ) :
    Binary.kernel (fun x e => t * M.weights n x e) (1/(n:ℝ)) = M.channel t := by
  funext x
  unfold Binary.kernel trial Model.channel
  congr 1
  funext e
  dsimp only [Model.rate,Model.weights]
  congr 1
  ring

theorem scaled_cost (t : ℝ) (n : ℕ) (F : L → L → ℝ) :
    Drift.cost (M.iid n) (fun x e => t*M.weights n x e)
      (fun x e => F (x e.val.1) (x e.val.2)) (1/(n:ℝ)) = M.pairPower t n F := by
  unfold Drift.cost pairPower obsLaw post Model.law Model.post
  rw [M.scaled_channel]

end SBM
end Visibility

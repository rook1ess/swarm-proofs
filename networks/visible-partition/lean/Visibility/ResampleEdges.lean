module
public import Visibility.ResampleLabels

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Perturb
variable {p q r a : ℝ}

def edit (p q r a : ℝ) (old change : Bool) :=
  if change then (q-(1-r)*(a*p))/r else if old then a else 0

theorem edit_valid (hr : 0 < r) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hl : (1-r)*(a*p) ≤ q) (hu : q ≤ (1-r)*(a*p)+r) (b c : Bool) :
    edit p q r a b c ∈ Set.Icc (0:ℝ) 1 := by
  cases c
  · cases b
    · simp [edit]
    · exact ha
  exact ⟨div_nonneg (sub_nonneg.mpr hl) hr.le,(div_le_one hr).mpr (by linarith)⟩

theorem edit_coin (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hl : (1-r)*(a*p) ≤ q) (hu : q ≤ (1-r)*(a*p)+r) :
    (coin p).output (fun b => (coin r).output fun c => coin (edit p q r a b c)) = coin q := by
  apply weights_ext
  intro i
  have hv := edit_valid hr.1 ha hl hu
  have hr' : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  have hne := hr.1.ne'
  simp only [output,coin_mean hp,coin_mean hr']
  cases i <;> simp only [coin,Bool.false_eq_true,↓reduceIte,clip_eq (hv _ _).1 (hv _ _).2,
    clip_eq hq.1 hq.2] <;> simp only [edit,Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

variable {I : Type*} [Fintype I] [DecidableEq I]

def updateLaw (p q r a : I → ℝ) (g m : I → Bool) :=
  toss (fun i => edit (p i) (q i) (r i) (a i) (g i) (m i))

theorem edit_mean {p q r a : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hr : ∀ i, r i ∈ Set.Ioc (0:ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ i, (1-r i)*(a i*p i) ≤ q i) (hu : ∀ i, q i ≤ (1-r i)*(a i*p i)+r i)
    (F : (I → Bool) → ℝ) :
    (toss q).expect F = (toss r).expect fun m =>
      (toss p).expect fun g => (updateLaw p q r a g m).expect F := by
  let K := fun i b c => coin (edit (p i) (q i) (r i) (a i) b c)
  let H := fun i b => (coin (r i)).output (K i b)
  have h (g : I → Bool) : (toss r).expect (fun m => (updateLaw p q r a g m).expect F) =
      (pi fun i => H i (g i)).expect F := expect_iterated _ (fun i => K i (g i)) F
  have he (i) : (coin (p i)).output (H i) = coin (q i) :=
    edit_coin (hp i) (hq i) (hr i) (ha i) (hl i) (hu i)
  rw [swap_expect (toss r) (toss p)]
  simp only [h]
  have hv := expect_iterated (fun i => coin (p i)) H F
  simp only [he] at hv
  exact hv.symm

end Perturb
end Visibility

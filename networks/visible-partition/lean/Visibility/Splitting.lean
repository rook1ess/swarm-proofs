module
public import Visibility.Perturb
public import Visibility.Quotient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Real

variable {L : Type*} [Fintype L] {M : SBM L} {t : ℝ}

def amp (a : L) := (((Fintype.equivFin L a).val : ℝ) + 1)⁻¹

theorem amp_pos (a : L) : 0 < amp a := by unfold amp; positivity

theorem amp_le (a : L) : |amp a| ≤ 1 := by
  rw [abs_of_pos (amp_pos a)]
  exact inv_le_one_of_one_le₀ (by simp)

def mark (a : L × Bool) := amp a.1 * sign a.2

theorem mark_inj : Function.Injective (mark (L := L)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he : amp a = amp b := by
    simpa [mark,abs_mul,abs_of_pos (amp_pos _)] using congrArg abs h
  have hab : a = b := by
    unfold amp at he
    exact (Fintype.equivFin L).injective (Fin.ext
      (Nat.cast_injective (add_right_cancel (inv_inj.mp he))))
  subst b
  have hij : sign i = sign j := mul_left_cancel₀ (amp_pos a).ne' h
  cases i <;> cases j <;> norm_num [sign] at *

/-- A positive perturbation in actual intensities, chosen for fixed t. -/
structure Scale (M : SBM L) (t : ℝ) where
  ht : 0 < t
  d : ℝ
  pos : 0 < d
  small : d^2 ≤ 1/2
  lower : ∀ a b, d < √(t*M.kernel a b)

theorem scale_exists (M : SBM L) (ht : 0 < t) : Nonempty (Scale M t) := by
  have : Nonempty L := M.inhabited
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ
    (fun z : L × L => √(t*M.kernel z.1 z.2)) Finset.univ_nonempty
  let d := min (1/2) (√(t*M.kernel z.1 z.2)/2)
  have hp := sqrt_pos.mpr (mul_pos ht (M.positive z.1 z.2))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨⟨ht,d,hd,?_,?_⟩⟩
  · have hb : d ≤ 1/2 := min_le_left _ _
    nlinarith
  · intro a b
    apply lt_of_lt_of_le _ (hz (a,b) (Finset.mem_univ _))
    exact (min_le_right _ _).trans_lt (by linarith)

namespace Scale
variable (S : Scale M t)

def fine : SBM (L × Bool) where
  prior := M.prior.bind fun _ => fair
  full a := mul_pos (M.full a.1) (by cases a.2 <;> norm_num [fair,coin,clip])
  kernel a b := (t*M.kernel a.1 b.1 + S.d/2 * √(t*M.kernel a.1 b.1) * (mark a * mark b)) / t
  positive a b := div_pos (kernel_range (mul_pos S.ht (M.positive _ _))
    (half_pos S.pos) ((half_lt_self S.pos).trans (S.lower _ _))
    (prod_abs (signed_abs (amp_le _) _) (signed_abs (amp_le _) _))).1 S.ht
  symmetric a b := by rw [M.symmetric a.1 b.1,mul_comm (mark a) (mark b)]

theorem average_row (a : L × Bool) (b : L) :
    fair.expect (fun j => S.fine.kernel a (b,j)) = M.kernel a.1 b := by
  rw [fair_mean]
  simp only [fine,mark,sign,Bool.false_eq_true,↓reduceIte]
  have ht := S.ht
  field_simp
  ring

/-- Even twins of the original model can be split into mutually distinct rows. -/
theorem distinct : Function.Injective S.fine.kernel := by
  intro a b h
  have he : M.kernel a.1 a.1 = M.kernel b.1 a.1 := by
    rw [← S.average_row a a.1,← S.average_row b a.1,h]
  have hh := congrFun h (a.1,true)
  change (_ + _ * (mark a * mark (a.1,true))) / t =
    (_ + _ * (mark b * mark (a.1,true))) / t at hh
  simp only [he] at hh
  have hp := mul_pos (half_pos S.pos) (sqrt_pos.mpr (mul_pos S.ht (M.positive b.1 a.1)))
  have hv : mark (a.1,true) ≠ 0 := by simpa [mark,sign] using (amp_pos a.1).ne'
  exact mark_inj (mul_right_cancel₀ hv (mul_left_cancel₀ hp.ne'
    (add_left_cancel ((div_left_inj₀ S.ht.ne').mp hh))))

def parent (L : Type*) : Grouping (L × Bool) L :=
  ⟨Prod.fst,fun a => ⟨(a,true),rfl⟩⟩

variable [DecidableEq L]

theorem on_parent (c : L) (f : L × Bool → ℝ) :
    (∑ a, S.fine.part (parent L) c a * f a) =
      M.prior.weight c * fair.expect (fun i => f (c,i)) := by
  rw [Fintype.sum_prod_type]
  simp only [SBM.part,parent,fine,FiniteLaw.bind,ite_mul,zero_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq',← Finset.mul_sum,expect]

theorem parent_weight (c : L) :
    (S.fine.coarsePrior (parent L)).weight c = M.prior.weight c := by
  simpa [SBM.coarsePrior] using S.on_parent c (fun _ => 1)

theorem parent_row (a : L × Bool) (c : L) :
    S.fine.row (parent L) a c = M.prior.weight c * M.kernel a.1 c :=
  (S.on_parent c (S.fine.kernel a)).trans (by rw [S.average_row])

theorem equitable : S.fine.Equitable (parent L) := by
  intro a b h c
  change a.1 = b.1 at h
  rw [S.parent_row,S.parent_row,h]

theorem parent_kernel (a c : L) :
    (S.fine.quotient (parent L)).kernel a c = M.kernel a c := by
  have h := S.fine.quotient_row _ S.equitable (a,true) c
  rw [S.parent_row,S.parent_weight,mul_div_cancel_left₀ _ (M.full c).ne'] at h
  exact h

end Scale
end Visibility

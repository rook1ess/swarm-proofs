module
public import Visibility.ChosenMark

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Net Astra.Binary Real

namespace Net.Experiment
variable (E : Experiment) (m : ℕ) [NeZero m]

def soft : HeldScore (E.front m) m := fun g v i =>
  let h := E.anchor m g
  let p := pgf_interval h ⟨zero_le_one,le_rfl⟩ (v i)
  ⟨pgf h 1 (v i),(by norm_num : (-1:ℝ) ≤ 0).trans p.1,p.2⟩

def blockSoft := full (E.soft m)

def amplitude (b : ℝ) := exp (-(E.u*b)) * (E.u * E.spacing)

theorem amplitude_pos (b : ℝ) : 0 < E.amplitude b :=
  mul_pos (exp_pos _) (mul_pos E.u_pos E.spacing_pos)

end Net.Experiment

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
    {m k : ℕ} [NeZero k] {s b : ℝ}

def starContrast (a i : L) (h : Mark (Fin k)) (z : L × Obs (Fin k)) :=
  pgf h 1 z.2 * M.contrast a i z.1

omit [NeZero k] in
theorem contrast_expect (a i : L) (h : Mark (Fin k)) (x : Labels k L) :
    (M.freshLaw s x).expect (M.starContrast a i h) =
      (M.fan s a x).expect (pgf h 1) - (M.fan s i x).expect (pgf h 1) := by
  rw [freshLaw,expect_bind]
  simp only [starContrast,expect_mul_right,contrast,mul_sub,expect_sub]
  rw [M.tag_mean,M.tag_mean]

theorem soft_amplitude {E : Experiment} [NeZero m]
    (hu : ∀ a i, M.kernel a i ≤ b) (sm : Small (E.u/E.front m) b)
    (h : Mark (Fin (E.front m))) (x : Labels (E.front m) L) (a i : L)
    (he : E.spacing ≤ |M.intensity h x a - M.intensity h x i|) :
    E.amplitude b ≤ |(M.freshLaw E.u x).expect (M.starContrast a i h)| +
      4*E.u^2*b^2/E.front m := by
  have hl (a : L) := mul_le_mul_of_nonneg_left (M.intensity_le hu h x a) E.u_pos.le
  have h₀ := exp_separation (hl a) (hl i)
  rw [← mul_sub,abs_mul,abs_of_pos E.u_pos] at h₀
  have hv : E.amplitude b ≤ |exp (-(E.u*M.intensity h x a)) - exp (-(E.u*M.intensity h x i))| :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he E.u_pos.le)
      (exp_pos _).le).trans h₀
  have hs (c : L) := M.star_pgf sm hu h (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) c x
  simp only [one_mul] at hs
  rw [M.contrast_expect]
  let G := fun c => (M.fan E.u c x).expect (pgf h 1)
  let F := fun c => exp (-(E.u*M.intensity h x c))
  have h₁ := abs_sub_le (F a) (G a) (F i)
  have h₂ := abs_sub_le (G a) (G i) (F i)
  rw [abs_sub_comm (F a) (G a)] at h₁
  unfold G F at h₁ h₂
  rw [show 4*E.u^2*b^2/E.front m = 2*(2*E.u^2*b^2/E.front m) by ring]
  linarith only [hv,h₁,h₂,hs a,hs i]

theorem soft_error (E : Experiment) (a i : L) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ c, |M.contrast a i c| ≤ B) (m : ℕ) [NeZero m]
    (z : Sample (E.front m) L) :
    (M.spokes m E.u z.1).expect (fun v =>
      abs (testCorr (M.contrast a i) (E.soft m) (z,v) -
        abs ((M.freshLaw E.u z.1).expect (M.starContrast a i (E.anchor m z.2))))) ≤
      2*B/Real.sqrt m := by
  let f := M.starContrast a i (E.anchor m z.2)
  have h (y : L × Obs (Fin (E.front m))) : |f y| ≤ B := by
    have hp := pgf_interval (E.anchor m z.2) (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from
      ⟨zero_le_one,le_rfl⟩) y.2
    unfold f starContrast
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (hf _)
  apply le_trans _ (iid_fluctuation (n := m) (M.freshLaw E.u z.1) f hB h)
  apply expect_mono
  intro v
  exact abs_abs_sub_abs_le_abs_sub (empiricalMean f v) ((M.freshLaw E.u z.1).expect f)

end SBM
end Visibility

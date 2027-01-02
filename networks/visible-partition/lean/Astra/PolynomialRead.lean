module

public import Astra.PairRead

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

variable {ι : Type*} {l : Filter ι}

theorem dies_coeff (s : Finset ℕ) (f : ℕ → ι → ℝ)
    (h : ∀ t : ℝ, Dies l (fun i => ∑ k ∈ s, t^k*f k i)) {j : ℕ} (hj : j ∈ s) :
    Dies l (f j) := by
  induction s using Finset.induction_on generalizing f j with
  | empty => simp at hj
  | @insert k s hk ih =>
    have he : ∀ (j : ℕ), j ∈ s → Dies l (f j) := by
      intro m hm
      let g (n : ℕ) i := ((2:ℝ)^n-2^k)*f n i
      have hg (t : ℝ) : Dies l (fun i => ∑ n ∈ s, t^n*g n i) := by
        have hp := (h (2*t)).sub ((h t).mul (2^k))
        convert hp using 1
        ext i
        simp only [Finset.sum_insert hk,mul_add,mul_pow]
        rw [mul_assoc,add_sub_add_left_eq_sub]
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by unfold g; ring
      have hne : (2:ℝ)^m ≠ 2^k := by
        intro hh
        exact hk ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hh ▸ hm)
      exact Dies.strip (sub_ne_zero.mpr hne) (ih g hg hm)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have hi := h 1
      simp only [one_pow,one_mul,Finset.sum_insert hk] at hi
      simpa only [add_sub_cancel_right] using!
        hi.sub (Dies.sum (f := f) s he)
    exact he j hj

variable {L : Type} [Fintype L] {D : Evaluator L} {E : ι → Evaluator L}

theorem LinearEval.sum {I : Type*} (h : LinearEval D) (s : Finset I) (f : I → Msg L → ℝ)
    (hf : ∀ j, Continuous (f j)) :
    D (fun u => ∑ j ∈ s, f j u) = ∑ j ∈ s, D (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [h.plus (hf j) (continuous_finsetSum s fun i _ => hf i),ih]

def Fades (l : Filter ι) (E : ι → Evaluator L) (f : Msg L → ℝ) :=
  Dies l (fun i => E i f)

theorem Fades.scale {f : Msg L → ℝ} (h : Fades l E f) (hd : ∀ i, LinearEval (E i))
    (hf : Continuous f) (c : ℝ) : Fades l E (fun u => c*f u) := by
  unfold Fades
  simp_rw [fun i => (hd i).scale hf c]
  exact Dies.mul h _

theorem Fades.sum {I : Type*} (hd : ∀ i, LinearEval (E i)) (s : Finset I)
    (f : I → Msg L → ℝ) (hf : ∀ j, Continuous (f j)) (h : ∀ j ∈ s, Fades l E (f j)) :
    Fades l E (fun u => ∑ j ∈ s, f j u) := by
  unfold Fades
  simp_rw [fun i => (hd i).sum s f hf]
  exact Dies.sum (f := fun j i => E i (f j)) s h

end Astra

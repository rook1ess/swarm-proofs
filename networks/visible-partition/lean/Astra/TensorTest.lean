module

public import Astra.Compression

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L : Type} [Fintype L] {k j : ℕ} {f g : Msg L → ℝ}

theorem SampleTest.multiply (hf : SampleTest k f) (hg : SampleTest j g) :
    SampleTest (k+j) (fun u => f u*g u) := by
  induction hf with
  | zero a ha =>
    rw [zero_add]
    induction hg with
    | zero c hc =>
      apply SampleTest.zero
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hc
    | @step j F hF ih =>
      have he u : a*(∑ i, (u : Msg L).val i * F i u) = ∑ i, u.val i*(a*F i u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      simp_rw [he]
      exact .step (fun i u => a*F i u) ih
  | @step k F hF ih =>
    rw [Nat.succ_add]
    simp_rw [Finset.sum_mul,mul_assoc]
    exact .step (fun i u => F i u*g u) ih

theorem SampleTest.moment (hf : SampleTest 1 f) (k : ℕ) :
    SampleTest k (fun u => f u^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact .zero _ (by norm_num)
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.multiply hf

def tensor (w : L → Msg L → ℝ) (u v : Msg L) := u.dist.expect fun a => w a v

variable {w : L → Msg L → ℝ} (hw : ∀ a, SampleTest 1 (w a))

include hw in
theorem tensor_one (u : Msg L) : SampleTest 1 (tensor w u) := SampleTest.mean u.dist _ hw

include hw in
theorem tensor_cont : Continuous (Function.uncurry (tensor w)) :=
  continuous_finsetSum _ fun a _ => ((coord_cont a).comp continuous_fst).mul
    ((hw a).cont.comp continuous_snd)

theorem factorize {x A : ℝ} (h : |x| ≤ A) :
    ∃ c, |c| ≤ 1 ∧ x = A*c := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with he|he
  · rw [← he,abs_nonpos_iff] at h
    exact ⟨0,by norm_num,by simp [h]⟩
  exact ⟨x/A,by rw [abs_div,abs_of_pos he,div_le_one he]; exact h,(mul_div_cancel₀ x he.ne').symm⟩

variable {D E : Evaluator L} {A B r : ℝ}

include hw in
theorem tensor_factor (he : LinearEval E) (hb : SampleBound E B r)
    (k : ℕ) (hf : SampleTest j f) :
    ∃ g, SampleTest k g ∧ ∀ u : Msg L,
      E (fun v => f v*tensor w u v^k) = B*r^(k+j)*g u := by
  induction k generalizing f j with
  | zero =>
    obtain ⟨c,hc,hh⟩ := factorize (hb j _ hf)
    exact ⟨fun _ => c,.zero _ hc,by simp [hh]⟩
  | succ k ih =>
    choose g hg ha using fun a => ih (hf.multiply (hw a))
    refine ⟨_,SampleTest.step g hg,fun u => ?_⟩
    let F (a : L) (v : Msg L) := f v*w a v*tensor w u v^k
    have hc (a : L) : Continuous (F a) :=
      (hf.cont.mul (hw a).cont).mul ((tensor_one hw u).cont.pow k)
    have ht (v : Msg L) : f v*tensor w u v^(k+1) = ∑ a, u.val a*F a v := by
      rw [pow_succ',show tensor w u v = ∑ a, u.val a*w a v from rfl,
        Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold F tensor Msg.dist expect; ring
    simp_rw [ht]
    rw [he.sum _ (fun a v => u.val a*F a v) (fun a => continuous_const.mul (hc a)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [he.scale (hc a),show E (F a) = _ from ha a u]
    rw [show k+1+j=k+(j+1) by omega]
    ring

include hw in
theorem tensor_bound (hd : LinearEval D) (he : LinearEval E)
    (ha : SampleBound D A r) (hb : SampleBound E B r) (hr : 0 ≤ r) (k : ℕ) :
    |D (fun u => E (fun v => tensor w u v^k))| ≤ A*B*(r^2)^k := by
  obtain ⟨g,hg,hh⟩ := tensor_factor hw he hb k (.zero 1 (by norm_num))
  simp only [one_mul,Nat.add_zero] at hh
  rw [funext hh,hd.scale hg.cont,abs_mul,abs_of_nonneg (mul_nonneg hb.nonneg (pow_nonneg hr _))]
  apply (mul_le_mul_of_nonneg_left (ha k g hg)
    (mul_nonneg hb.nonneg (pow_nonneg hr _))).trans_eq
  rw [← pow_mul,mul_comm 2 k,pow_mul]
  ring

end Astra

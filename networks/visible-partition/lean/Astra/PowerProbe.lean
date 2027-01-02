module

public import Astra.LogSeries

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology FiniteLaw

variable {L : Type} [Fintype L] {D : Evaluator L} {f : Msg L → ℝ} {t : ℝ}

theorem SampleTest.power {w : L → ℝ} (hw : ∀ i, |w i| ≤ 1) (k : ℕ) :
    SampleTest k (fun u => linearTest w u ^ k) := by
  have h (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
      SampleTest n (fun u => a*linearTest w u^n) := by
    induction n generalizing a with
    | zero =>
      simp only [pow_zero,mul_one]
      exact .zero a ha
    | succ n hi =>
      have he (u : Msg L) : a*linearTest w u^(n+1) =
          ∑ i, u.val i*(a*w i*linearTest w u^n) := by
        rw [pow_succ',← mul_assoc,linearTest,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [he]
      exact .step _ fun i => hi _ (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hw i))
  simpa only [one_mul] using! h 1 (by norm_num) k

theorem Limited.log_series [Nonempty L] (hd : Limited D) (hf : Continuous f)
    (hb : ∀ u, |f u| ≤ 1) (ht : |t| < 1) :
    HasSum (fun k : ℕ => logCoef k*t^(k+2)*D (fun u => f u^(k+2)))
      (D (fun u => Λ (1-t*f u))) := by
  let F (k : ℕ) (u : Msg L) := logCoef k*t^(k+2)*f u^(k+2)
  have hs : Summable (fun k : ℕ => |t|^(k+2)) := by
    simp only [pow_add]
    exact (hasSum_geometric_of_lt_one (abs_nonneg t) ht).summable.mul_right _
  have hc k : Continuous (F k) := continuous_const.mul (hf.pow _)
  have h (k) (u : Msg L) : |F k u| ≤ |t|^(k+2) := by
    unfold F
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (logCoef_range k).1]
    exact (mul_le_of_le_one_right (by have := (logCoef_range k).1; positivity)
      (pow_le_one₀ (abs_nonneg _) (hb u))).trans
        (mul_le_of_le_one_left (by positivity) (logCoef_range k).2)
  have hv (u : Msg L) : HasSum (fun k => F k u) (Λ (1-t*f u)) := by
    have hu : |t*f u| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb u)).trans_lt ht
    simpa only [F,mul_pow,mul_assoc] using! Astra.log_series hu
  have hh := hd.series hs hc h hv
  have he k : D (F k) = logCoef k*t^(k+2)*D (fun u => f u^(k+2)) :=
    hd.1.scale (hf.pow _) _
  simpa only [he] using! hh

def contrast (k : ℕ) := logCoef k * (1/3+2/3*(-1/2:ℝ)^(k+2))

theorem contrast_range (k : ℕ) : contrast k ∈ Set.Ioc (0:ℝ) 1 := by
  have hh : |(-1/2:ℝ)^(k+2)| ≤ 1/4 := by
    rw [abs_pow,pow_add]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (by norm_num))).trans
      (by norm_num)
  have ht := abs_le.mp hh
  exact ⟨mul_pos (logCoef_range k).1 (by linarith),
    (mul_le_of_le_one_left (by linarith) (logCoef_range k).2).trans (by linarith)⟩

def pairProbe (t x : ℝ) := 1/3*Λ (1-t*x) + 2/3*Λ (1-(-t/2)*x)

theorem Limited.pair_series [Nonempty L] (hd : Limited D) (hf : Continuous f)
    (hb : ∀ u, |f u| ≤ 1) (ht : |t| < 1) :
    HasSum (fun k : ℕ => contrast k*t^(k+2)*D (fun u => f u^(k+2)))
      (D (fun u => pairProbe t (f u))) := by
  have h' : |(-t/2)| < 1 := by rw [abs_div,abs_neg]; norm_num; linarith
  have hc (a : ℝ) (ha : |a| < 1) : Continuous (fun u => Λ (1-a*f u)) := by
    have h : Continuous (fun u => 1-a*f u) := continuous_const.sub (continuous_const.mul hf)
    have hp u : 0 < 1-a*f u := sub_pos.mpr ((le_abs_self _).trans_lt (by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb u)).trans_lt ha))
    exact ((h.mul (h.log fun u => (hp u).ne')).sub h).add continuous_const
  unfold pairProbe
  rw [hd.1 _ _ (hc _ ht) (hc _ h')]
  convert ((hd.log_series hf hb ht).mul_left (1/3)).add
    ((hd.log_series hf hb h').mul_left (2/3)) using 1
  funext k
  simp only [contrast,show -t/2=(-1/2:ℝ)*t by ring,mul_pow]
  ring

end Astra

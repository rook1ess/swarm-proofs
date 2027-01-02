module

public import Astra.SampleWords

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}
    (h : Histogram L k)

def histTest (u : Msg L) :=
  (sampleLaw u k).expect fun z => if hist z = h then (1:ℝ) else 0

theorem hist_sample : SampleTest k (histTest h) :=
  sample_word fun _ => by split <;> norm_num

def histSet := Finset.univ.filter (fun z : Labels k L => hist z = h)

theorem average_hist {g : Labels k L → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    ∃ c, |c| ≤ 1 ∧ ∑ z ∈ histSet h, g z = c * (histSet h).card := by
  have he : |∑ z ∈ histSet h, g z| ≤ (histSet h).card := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s := histSet h) (fun z _ => hg z)
  obtain ⟨c,hc,hh⟩ := factorize he
  exact ⟨c,hc,hh.trans (mul_comm _ _)⟩

theorem hist_expansion {f : Msg L → ℝ} (hf : SampleTest k f) :
    ∃ c : Histogram L k → ℝ, (∀ h, |c h| ≤ 1) ∧
    f = fun u => ∑ h, c h*histTest h u := by
  obtain ⟨g,hg,rfl⟩ := hf.word
  choose c hc he using fun h => average_hist h hg
  refine ⟨c,hc,?_⟩
  ext u
  have ht (h : Histogram L k) :
      c h*histTest h u =
        ∑ z, if hist z=h then (sampleLaw u k).weight z*g z else 0 := by
    let a := ∏ i, u.val i ^ (h i).val
    have hm z (hz : z ∈ histSet h) : (sampleLaw u k).weight z = a := by
      rw [hist_mass,(Finset.mem_filter.mp hz).2]
    have hv : histTest h u = ∑ z ∈ histSet h, (sampleLaw u k).weight z := by
      simp [histTest,expect,histSet,Finset.sum_filter]
    rw [hv,← Finset.sum_filter]
    change _ = ∑ z ∈ histSet h, _
    have h₁ : ∑ z ∈ histSet h, (sampleLaw u k).weight z = ∑ _ ∈ histSet h, a :=
      Finset.sum_congr rfl hm
    have h₂ : ∑ z ∈ histSet h, (sampleLaw u k).weight z*g z = a*∑ z ∈ histSet h, g z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z hz => by rw [hm z hz]
    rw [h₁,h₂,he,Finset.sum_const,nsmul_eq_mul]
    ring
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp [expect]

theorem hist_square {D : Evaluator L} (hd : LinearEval D) {f : Msg L → ℝ} (hf : SampleTest k f) :
    (D f)^2 ≤ (Fintype.card (Histogram L k):ℝ)*∑ h : Histogram L k, (D (histTest h))^2 := by
  obtain ⟨c,hc,rfl⟩ := hist_expansion hf
  rw [hd.sum _ (fun h u => c h*histTest h u)
    (fun h => continuous_const.mul (hist_sample h).cont)]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [Finset.card_univ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro h _
  rw [hd.scale (hist_sample h).cont]
  exact sq_le_sq.mpr (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc h))

end Astra

module

public import Astra.HighSamples

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Filter Topology

variable {L I : Type} [Fintype L] [Fintype I] {k j : ℕ} {f g : Msg L → ℝ}

theorem SampleTest.raise (hf : SampleTest k f) : SampleTest (k+1) f := by
  have he (u : Msg L) : ∑ i, u.val i = 1 := u.property.2
  simpa only [← Finset.sum_mul,he,one_mul] using!
    SampleTest.step (fun _ : L => f) fun _ => hf

theorem SampleTest.combine (hf : SampleTest k f) (hg : SampleTest k g)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : SampleTest k (fun u => a*f u+(1-a)*g u) := by
  have he := SampleTest.mean (coin a) (fun b => if b then f else g)
    (fun b => by cases b; exact hg; exact hf)
  simpa only [coin_mean ha,Bool.false_eq_true,↓reduceIte] using! he

theorem SampleTest.scale (hf : SampleTest k f) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    SampleTest k (fun u => a*f u) := by
  simpa only [mul_zero,add_zero] using! hf.combine (.const k 0 (by norm_num)) ha

theorem SampleTest.unpack (hf : SampleTest (k+1) f) :
    ∃ g : L → Msg L → ℝ, (∀ i, SampleTest k (g i)) ∧
    f = fun u => u.dist.expect fun i => g i u := by
  cases hf with
  | step g h => exact ⟨g,h,rfl⟩

theorem Prefix.input {P : Msg L → FiniteLaw I} (hp : Prefix j P) :
    Prefix (j+1) (fun u => (P u).bind fun _ => u.dist) := by
  intro k f hf
  simp only [expect_bind]
  rw [show k+(j+1)=k+1+j by omega]
  apply hp (k+1)
  exact fun i => SampleTest.step (fun z => f (i,z)) fun z => hf _

/-- A reweighting accessible by rejection sampling with acceptance probability at least δ. -/
structure Accept (T : Msg L → Msg L) (δ : ℝ) (a : L → ℝ) : Prop where
  range : δ ∈ Set.Ioo (0:ℝ) 1
  cont : Continuous T
  rates : ∀ i, a i ∈ Set.Icc δ 1
  step : ∀ (u : Msg L) (g : L → ℝ),
    u.dist.expect (fun i => a i*g i) = u.dist.expect a * (T u).dist.expect g

namespace Accept
variable {T : Msg L → Msg L} {δ : ℝ} {a : L → ℝ}

def adjust (δ : ℝ) (a : L → ℝ) (i : L) := (a i-δ)/(1-δ)

theorem adjusted (h : Accept T δ a) (i : L) : adjust δ a i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (h.rates i).1) (sub_nonneg.mpr h.range.2.le),
    (div_le_one (sub_pos.mpr h.range.2)).mpr (by linarith [(h.rates i).2])⟩

theorem equation (h : Accept T δ a) (u : Msg L) (g : L → ℝ) :
    (T u).dist.expect g =
      δ*u.dist.expect g +
      (1-δ)*u.dist.expect (fun i =>
        adjust δ a i*g i + (1-adjust δ a i)*(T u).dist.expect g) := by
  have he (i : L) : δ*g i+(1-δ)*(adjust δ a i*g i+(1-adjust δ a i)*(T u).dist.expect g) =
      a i*g i+(1-a i)*(T u).dist.expect g := by
    have ht := sub_pos.mpr h.range.2
    unfold adjust
    field_simp
    ring
  rw [← expect_mul_left,← expect_mul_left,← expect_add]
  simp only [he,expect_add,expect_mul_right,expect_sub,expect_const,h.step]
  ring

end Accept
end Astra

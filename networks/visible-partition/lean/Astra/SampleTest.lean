module

public import Astra.Update

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw
variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]

/-- Expected bounded payoff from k independent labels sampled from one message. -/
inductive SampleTest : ℕ → (Msg L → ℝ) → Prop
  | zero (c : ℝ) (hc : |c| ≤ 1) : SampleTest 0 (fun _ => c)
  | step {k : ℕ} (f : L → Msg L → ℝ) (hf : ∀ i, SampleTest k (f i)) :
      SampleTest (k+1) (fun u => ∑ i, u.val i * f i u)

def Msg.dist (u : Msg L) : FiniteLaw L := ⟨u.val,u.property.1,u.property.2⟩

theorem SampleTest.bound {k : ℕ} {f : Msg L → ℝ} (h : SampleTest k f) (u : Msg L) :
    |f u| ≤ 1 := by
  induction h with
  | zero c hc => exact hc
  | step g hg ih => exact u.dist.abs_expect_le (f := fun i => g i u) ih

theorem SampleTest.cont {k : ℕ} {f : Msg L → ℝ} (h : SampleTest k f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | step g hg ih => exact continuous_finsetSum _ fun i _ => (coord_cont i).mul (ih i)

theorem SampleTest.const (k : ℕ) (c : ℝ) (hc : |c| ≤ 1) :
    SampleTest (L := L) k (fun _ => c) := by
  induction k with
  | zero => exact .zero _ hc
  | succ k ih =>
    have he (u : Msg L) : ∑ i, u.val i = 1 := u.property.2
    simpa only [← Finset.sum_mul,he,one_mul] using
      (SampleTest.step (fun _ : L => fun _ : Msg L => c) (fun _ => ih))

theorem SampleTest.mean (p : FiniteLaw I) {k : ℕ} (f : I → Msg L → ℝ)
    (hf : ∀ i, SampleTest k (f i)) :
    SampleTest k (fun u => p.expect fun i => f i u) := by
  induction k generalizing f with
  | zero =>
    have he (i : I) : ∃ c, |c| ≤ 1 ∧ f i = fun _ => c := by
      generalize hv : f i = g
      have hi := hf i
      rw [hv] at hi
      cases hi with
      | zero c h => exact ⟨c,h,rfl⟩
    choose c hc hh using he
    simp_rw [hh]
    exact .zero _ (p.abs_expect_le hc)
  | succ k ih =>
    have he (i : I) : ∃ g : L → Msg L → ℝ, (∀ j, SampleTest k (g j)) ∧
        f i = fun u => ∑ j, u.val j * g j u := by
      generalize hv : f i = t
      have hi := hf i
      rw [hv] at hi
      cases hi with
      | step g h => exact ⟨g,h,rfl⟩
    choose g hg hh using he
    simp_rw [hh]
    have he' (u : Msg L) : p.expect (fun i => ∑ j, u.val j * g i j u) =
        ∑ j, u.val j * p.expect (fun i => g i j u) := by
      rw [expect_fintype_sum _ (fun j i => u.val j * g i j u)]
      simp only [expect_mul_left]
    simp_rw [he']
    exact .step (fun j u => p.expect (fun i => g i j u)) fun j => ih _ fun i => hg i j

/-- Prefix observations whose cost in independent samples is at most j. -/
def Prefix (j : ℕ) (P : Msg L → FiniteLaw I) := ∀ (k : ℕ) (f : I → Msg L → ℝ),
    (∀ i, SampleTest k (f i)) → SampleTest (k+j) (fun u => (P u).expect fun i => f i u)

theorem Prefix.nil (p : FiniteLaw I) : Prefix (L := L) 0 (fun _ => p) :=
  fun _ f hf => SampleTest.mean p f hf

theorem Prefix.fixed {j : ℕ} {P : Msg L → FiniteLaw I} (hp : Prefix j P) (q : FiniteLaw J) :
    Prefix j (fun u => (P u).bind fun _ => q) := by
  intro k f hf
  simp only [expect_bind]
  exact hp k _ fun i => SampleTest.mean q (fun z => f (i,z)) fun z => hf (i,z)

theorem Prefix.next {j : ℕ} {P : Msg L → FiniteLaw I} (hp : Prefix j P)
    (Q : L → FiniteLaw J) :
    Prefix (j+1) (fun u => (P u).bind fun _ => u.dist.output Q) := by
  intro k f hf
  simp only [expect_bind,output_expect]
  rw [show k+(j+1)=k+1+j by omega]
  apply hp (k+1)
  intro i
  exact .step (fun a u => (Q a).expect fun z => f (i,z) u)
    fun a => SampleTest.mean (Q a) (fun z => f (i,z)) fun z => hf (i,z)

end Astra

module

public import Astra.SharpEnergy

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw
variable {L : Type} [Fintype L] {k : ℕ}

def sampleLaw (u : Msg L) (k : ℕ) := pi (fun _ : Fin k => u.dist)

theorem sample_cons (u : Msg L) (g : Labels (k+1) L → ℝ) :
    (sampleLaw u (k+1)).expect g =
      u.dist.expect (fun i => (sampleLaw u k).expect (fun z => g (Fin.cons i z))) := by
  let e := Signal.adjoin L k
  have he := Fintype.sum_equiv e
    (fun z => (u.dist.bind (fun _ => sampleLaw u k)).weight z*g (e z))
    (fun z => (sampleLaw u (k+1)).weight z*g z)
    (fun z => by simp [sampleLaw,pi,FiniteLaw.bind,e,Signal.adjoin,Fin.prod_univ_succ])
  refine he.symm.trans ?_
  change (u.dist.bind (fun _ => sampleLaw u k)).expect (fun z => g (e z)) = _
  rw [expect_bind]
  rfl

theorem sample_word {g : Labels k L → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    SampleTest k (fun u => (sampleLaw u k).expect g) := by
  induction k with
  | zero =>
    let z : Labels 0 L := default
    have hh (u : Msg L) : (sampleLaw u 0).expect g = g z :=
      ((sampleLaw u 0).expect_congr (g := fun _ => g z) fun x => congrArg g
        (Subsingleton.elim x z)).trans (expect_const _ _)
    simp_rw [hh]
    exact .zero _ (hg _)
  | succ k ih =>
    simp_rw [sample_cons]
    exact .step (fun a u => (sampleLaw u k).expect (fun z => g (Fin.cons a z)))
      fun a => ih (fun _ => hg _)

theorem SampleTest.word {f : Msg L → ℝ} (hf : SampleTest k f) :
    ∃ g : Labels k L → ℝ, (∀ z, |g z| ≤ 1) ∧ f = fun u => (sampleLaw u k).expect g := by
  induction hf with
  | zero c hc => exact ⟨fun _ => c,fun _ => hc,by simp⟩
  | @step k F hF ih =>
    choose g hg he using ih
    refine ⟨fun z => g (z 0) (Fin.tail z),fun _ => hg _ _,?_⟩
    ext u
    rw [sample_cons]
    simp only [he,Fin.cons_zero,Fin.tail_cons]
    rfl

abbrev Histogram (L : Type) (k : ℕ) := L → Fin (k+1)

variable [DecidableEq L]

def hist (z : Labels k L) (a : L) : Fin (k+1) :=
  ⟨(Finset.univ.filter (fun i => z i=a)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)⟩

theorem hist_mass (u : Msg L) (z : Labels k L) :
    (sampleLaw u k).weight z = ∏ a : L, u.val a ^ (hist z a).val := by
  change ∏ i, u.val (z i) = _
  have he (i : Fin k) : u.val (z i) = ∏ a : L, if z i=a then u.val a else 1 := by simp
  simp_rw [he]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_filter,Finset.prod_const]
  rfl

end Astra

module

public import Astra.PointLaw

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

def Covers (S : Sym L) (d : I → Balanced L) (ε : ℝ) :=
  ∀ μ : Law L, Centered μ → ∃ i, ∀ ν : Law L, Centered ν →
    |S.coupling μ ν - S.coupling (d i).val ν| ≤ ε

omit [DecidableEq L] [Nontrivial L] [Fintype I] [Nonempty I] in
theorem Covers.upper (h : Covers S d ε) {μ : Law L} (hm : Centered μ) :
    ∃ i : I, ∀ j : I,
      S.Hamiltonian (d i).val + (S.coupling μ (d j).val - S.coupling (d i).val (d j).val)
        ≤ S.Hamiltonian μ + 2*ε := by
  obtain ⟨i,hi⟩ := h μ hm
  refine ⟨i,fun j => ?_⟩
  have h₁ := (abs_le.mp (hi _ hm)).1
  have h₂ := (abs_le.mp (hi _ (d i).property)).1
  have h₃ := (abs_le.mp (hi _ (d j).property)).2
  unfold Sym.Hamiltonian
  linarith only [h₁,h₂,h₃,S.coupling_comm μ (d i).val]

omit [DecidableEq L] [Nontrivial L] [Fintype I] [Nonempty I] in
theorem Covers.lower (h : Covers S d ε) {μ : Law L} (hm : Centered μ) (i : I) :
    ∃ j : I, S.Hamiltonian μ ≤ S.Hamiltonian (d i).val +
      (S.coupling μ (d j).val - S.coupling (d i).val (d j).val) + 2*ε := by
  obtain ⟨Y,hY,D,he⟩ := S.separating_mark hm (d i).property
  obtain ⟨j,hj⟩ := h D.law D.law_centered
  refine ⟨j,?_⟩
  have h₁ := (abs_le.mp (hj _ hm)).2
  have h₂ := (abs_le.mp (hj _ (d i).property)).1
  rw [S.coupling_comm D.law μ,S.coupling_comm (d j).val μ] at h₁
  rw [S.coupling_comm D.law (d i).val,S.coupling_comm (d j).val (d i).val] at h₂
  linarith only [he,h₁,h₂]

def operator (S : Sym L) (d : I → Balanced L) (n : ℕ) [NeZero n]
    (v : Supply L → ℝ) (A : Supply L) :=
  Finset.univ.inf' Finset.univ_nonempty fun i : I =>
    Finset.univ.sup' Finset.univ_nonempty fun j : I =>
      v (A.addDir n (d j)) + (S.Hamiltonian (d i).val - S.coupling (d i).val (d j).val)

def iteration (S : Sym L) (d : I → Balanced L) (n : ℕ) [NeZero n]
    (init : Supply L → ℝ) : ℕ → Supply L → ℝ
  | 0 => init
  | k+1 => operator S d n (iteration S d n init k)

variable {A : Supply L} {v : Supply L → ℝ} {b : ℝ}

omit [DecidableEq L] in
theorem operator_le (i : I) (h : ∀ j, v (A.addDir n (d j)) +
      (S.Hamiltonian (d i).val - S.coupling (d i).val (d j).val) ≤ b) :
    operator S d n v A ≤ b := by
  apply le_trans (Finset.inf'_le _ (Finset.mem_univ i))
  exact Finset.sup'_le _ _ fun j _ => h j

omit [DecidableEq L] in
theorem le_operator (h : ∀ i, ∃ j, b ≤ v (A.addDir n (d j)) +
      (S.Hamiltonian (d i).val - S.coupling (d i).val (d j).val)) :
    b ≤ operator S d n v A := by
  apply Finset.le_inf'
  intro i _
  obtain ⟨j,hj⟩ := h i
  exact hj.trans (Finset.le_sup' (fun k => v (A.addDir n (d k)) +
    (S.Hamiltonian (d i).val - S.coupling (d i).val (d k).val)) (Finset.mem_univ j))

end Astra.Scheme

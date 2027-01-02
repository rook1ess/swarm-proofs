module

public import Astra.Quadrature
public import Astra.Increment

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw

variable {L : Type*} [Fintype L]

theorem exact_test {μ : Law L} (hm : Centered μ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Direction L Y),
      (∫ x, f x ∂D.law.toMeasure) = ∫ x, f x ∂μ.toMeasure := by
  let g (x : Msg L) : Option L → ℝ := fun a => a.elim (f x) x.val
  have hg : Continuous g := by
    apply continuous_pi
    intro a
    cases a with
    | none => exact hf
    | some a => exact coord_cont a
  obtain ⟨Y,hY,p,z,he⟩ := finite_integral μ hg
  have hc : Centered (p.atoms z) := by
    intro a
    rw [atoms_int]
    exact (he (some a)).trans (hm a)
  refine ⟨Y,hY,⟨p,z,hc⟩,?_⟩
  rw [Direction.law,atoms_int]
  exact he none

namespace Sym
variable (S : Sym L) {μ ν : Law L}

theorem test_coupling {ξ : Law L} (hm : Centered ξ) (μ ν : Law L) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Direction L Y),
      S.coupling μ D.law - S.coupling ν D.law =
        S.coupling μ ξ - S.coupling ν ξ := by
  obtain ⟨Y,hY,D,he⟩ := exact_test hm ((S.probe_cont μ).sub (S.probe_cont ν))
  simp only [Pi.sub_apply] at he
  rw [integral_sub (compact_int (S.probe_cont μ)) (compact_int (S.probe_cont ν)),
    integral_sub (compact_int (S.probe_cont μ)) (compact_int (S.probe_cont ν))] at he
  refine ⟨Y,hY,D,?_⟩
  rw [S.coupling_comm μ D.law,S.coupling_comm ν D.law,S.coupling_comm μ ξ,S.coupling_comm ν ξ]
  exact he

/-- A finite admissible direction comparing even non-comparable posterior laws.
    No positive definiteness on signed differences is needed. -/
theorem separating_mark (hm : Centered μ) (hn : Centered ν) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Direction L Y),
      S.Hamiltonian μ - S.Hamiltonian ν ≤ S.coupling μ D.law - S.coupling ν D.law := by
  obtain ⟨Y,hY,D,hd⟩ := S.test_coupling hm μ ν
  obtain ⟨Z,hZ,R,hr⟩ := S.test_coupling hn μ ν
  unfold Hamiltonian
  rcases le_total (S.coupling μ D.law - S.coupling ν D.law)
      (S.coupling μ R.law - S.coupling ν R.law) with h|h
  · exact ⟨Z,hZ,R,by linarith [S.coupling_comm μ ν]⟩
  · exact ⟨Y,hY,D,by linarith [S.coupling_comm μ ν]⟩

theorem energy_comparison (hm : Centered μ) (hn : Centered ν) {e : ℝ}
    (h : ∀ {Y : Type} [Fintype Y] (D : Direction L Y), S.coupling μ D.law -
      S.coupling ν D.law ≤ e) : S.Hamiltonian μ - S.Hamiltonian ν ≤ e := by
  obtain ⟨Y,hY,D,hh⟩ := S.separating_mark hm hn
  exact hh.trans (h D)

end Sym
end Astra

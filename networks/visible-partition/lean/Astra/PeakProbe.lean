module

public import Astra.PeakParts

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def probeTest (S : Sym L) (M P : ℝ) :=
  ∀ {t : ℝ} {A : Supply L} (h : Fits M t A)
      {μ ν : Law L} {a b δ : ℝ}, Centered μ → Centered ν →
      S.TestedBound (S.readError M (Supply.raw h) μ) a S.testBase →
      S.TestedBound (S.readError M (Supply.raw h) ν) b S.testBase →
      (∀ {Y : Type} [Fintype Y] (D : Direction L Y), S.coupling ν D.law-S.coupling μ D.law ≤ δ) →
      ∀ ρ : Law L, (S.coupling μ ρ-S.coupling ν ρ)^2 ≤
        P*(S.Hamiltonian μ-S.Hamiltonian ν+δ+(a+b)^2)

theorem residualCharge_le {A C D N : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hN : 0 ≤ N) :
    A ≤ residualCharge A C D N := by
  unfold residualCharge
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hN)

theorem probeCharge_pos {A C D N P : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    0 < probeCharge A C D N P := by
  have := hA.trans (residualCharge_le hC hD hA hN)
  simp only [probeCharge]
  positivity

namespace Peak
variable {h : Peak a x m T R K j t} {w A D P : ℝ} (r : h.Parts A w)

include r in
theorem Parts.probe (hK : startCost S T ≤ K) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hc : S.MarkedEstimate (room T) C)
    (hD : 0 ≤ D) (hd : ReadBound S T C D) (hP : 0 ≤ P) (hp : probeTest S (room T) P) :
    center (a.flip.gradient x h.small) m j - a.gradient x h.small (2*j) ≤
      probeCharge A C D (S.noiseLip (room T)) P * (w^4+j/R^2) := by
  let N := S.noiseLip (room T)
  let B := residualCharge A C D N
  let X := w^4+j/R^2
  let Z := C*Real.sqrt h.avgErr+N*(j/R^2)+D*Real.sqrt h.J+C*Real.sqrt h.err
  have hh := h.region (2*j) (by omega)
  have hn : 0 ≤ N := noiseLip_pos S hh.pos.le
  have hb : A ≤ B := residualCharge_le hC hD hA hn
  have hx : w^4 ≤ X := le_add_of_nonneg_right (by positivity)
  have ht : j/R^2 ≤ X := le_add_of_nonneg_left (by positivity)
  have hx' : 0 ≤ X := (by positivity : 0 ≤ w^4).trans hx
  have hi {z : ℝ} (hz : z ≤ A*w^8) : Real.sqrt z ≤ (A+1)*X := by
    rw [show w^8 = (w^4)^2 by ring] at hz
    exact (Ramp.simple_sqrt hA (by positivity) hz).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have hu : Z ≤ B*X := by
    unfold Z B residualCharge
    linarith only [mul_le_mul_of_nonneg_left (hi r.err₁) hC,
      mul_le_mul_of_nonneg_left (hi r.err₂) hC,mul_le_mul_of_nonneg_left (hi r.loss) hD,
      mul_le_mul_of_nonneg_left ht hn,mul_nonneg hA hx']
  have hg : h.Q ≤ B*X^2 := by
    have he := r.gap
    rw [show w^8 = (w^4)^2 by ring] at he
    exact he.trans (mul_le_mul hb (pow_le_pow_left₀ (by positivity) hx 2)
      (sq_nonneg _) (hA.trans hb))
  have he : (S.coupling h.ν (reveal L)-S.coupling h.μ (reveal L))^2 ≤ P*(h.Q+Z^2) :=
    hp hh h.mean₂ h.mean₁ (hd h)
      (a.point_residual x h.small h.built h.scale.large hc (2*j) hh) (h.marks hK) (reveal L)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hr := Ramp.quadratic hP (hA.trans hb) hx' hg hz hu he
  unfold ν at hr
  rw [a.flip.mix_coupling] at hr
  exact hr

end Peak
end Astra.Comp.Side

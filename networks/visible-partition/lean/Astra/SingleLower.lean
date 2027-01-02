module

public import Astra.Attenuate

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Supply
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {μ ν : Law L} {M t : ℝ} {A : Supply L} (h : Fits M t A)
    {f : Msg L → ℝ}

def layers : ℕ → Msg L → Msg L
  | 0 => id
  | k+1 => fun u => layers k (S.fade u)

def layerLaw : ℕ → Law L → Law L
  | 0 => id
  | k+1 => fun μ => layerLaw k (S.fadeLaw μ)

theorem layers_cont (k : ℕ) : Continuous (S.layers k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact ih.comp S.fade_cont

theorem layer_int (μ : Law L) (hf : Continuous f) (k : ℕ) :
    evalLaw (S.layerLaw k μ) f = evalLaw μ (fun u => f (S.layers k u)) := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih =>
    rw [layerLaw,ih]
    exact S.fade_int μ (hf.comp (S.layers_cont k))

theorem layer_center (hm : Centered μ) (k : ℕ) : Centered (S.layerLaw k μ) := by
  induction k generalizing μ with
  | zero => exact hm
  | succ k ih => exact ih (S.fade_center hm)

theorem layers_positive (hf : NonnegTest f) (k : ℕ) : NonnegTest (fun u => f (S.layers k u)) :=
  ⟨hf.1.comp (S.layers_cont k),fun μ hm =>
    (hf.2 _ (S.layer_center hm k)).trans_eq (S.layer_int μ hf.1 k)⟩

theorem layer_size [DecidableEq L] (μ ν : Law L) (k : ℕ) :
    sizeAt S.testBase (gapEval (S.layerLaw k μ) (S.layerLaw k ν)) ≤
      sizeAt S.testBase (gapEval μ ν) := by
  induction k generalizing μ ν with
  | zero => exact le_rfl
  | succ k ih => exact (ih _ _).trans S.fade_contraction

theorem tilt_center (hm : Centered μ) (k : ℕ) :
    Centered (⟨S.tiltRoot μ k,⟨S.tilt_total hm k⟩⟩ : Law L) := by
  intro a
  change (∫ u, u.val a ∂S.tiltRoot μ k) = _
  rw [tilt_int _ _ _ (coord_cont _)]
  exact S.root_mean hm a

theorem one_child (hM : 0 ≤ M) (hm : Centered μ) (hf : NonnegTest f) :
    Real.exp (-M)*M*evalLaw μ (fun u => f (S.fade u)) ≤ S.readValue M μ f := by
  let g : C(Msg L,ℝ) := ⟨f,hf.1⟩
  have hp k : 0 ≤ pois M k*S.response μ g k := by
    apply mul_nonneg (pois_nonneg hM k)
    have he := hf.2 _ (S.tilt_center hm k)
    change 0 ≤ ∫ u, f u ∂S.tiltRoot μ k at he
    rw [tilt_int _ _ _ hf.1] at he
    exact he
  have hs := S.read_sum hM μ g
  have hu := (hs.summable.le_tsum 1 (fun j _ => hp j)).trans_eq hs.tsum_eq
  rw [fade_response,pois,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at hu
  exact hu

include h in
theorem single_lower (hm : Centered μ) (hf : NonnegTest f) :
    Real.exp (-M)*t*evalLaw μ (fun u => f (S.fade u)) ≤ S.readValue M (raw h μ) f := by
  have hb : Centered (raw h μ) := by rw [raw_eq h ⟨μ,hm⟩]; exact (input h _).property
  apply le_trans _ (S.one_child h.pos.le hb hf)
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hg := S.fade_positive hf
  have he : 0 ≤ A.moment (fun u => f (S.fade u)) :=
    mul_nonneg A.nonneg (hg.2 A.law.val A.law.property)
  have ho := hg.2 _ trivial_centered
  rw [evalLaw,show (∫ u, f (S.fade u) ∂(trivialLaw L).toMeasure) = f (S.fade (origin L)) from
    integral_dirac _ _] at ho
  rw [evalLaw,evalLaw,raw_int _ _ hg.1]
  exact (le_add_of_nonneg_left he).trans
    (le_add_of_nonneg_right (mul_nonneg (by linarith [h.cap]) ho))

end Astra.Sym

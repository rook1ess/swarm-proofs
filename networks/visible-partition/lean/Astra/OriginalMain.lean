module

public import Astra.Main

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

/-- Raw Bernoulli mass and asymptotic assertions, with explicit input rates.
    The graph is indexed by unordered distinct pairs, represented by i < j. -/
theorem original_main (q : ℕ) (hq : 5 ≤ q) (a b : ℝ) (hab : b < a) (hb : 0 < b) :
    letI : NeZero q := ⟨by omega⟩
    letI : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by simp;omega)
    let r : Rates := ⟨a,b,hb,hab⟩
    let S := r.sym q (by omega)
    let d := (a+((q:ℝ)-1)*b)/q
    let lam := (a-b)/(a+((q:ℝ)-1)*b)
    (∀ n : ℕ, a ≤ n → ∀ (x : Labels n (Fin q)) (g : Graph n),
      (S.model.joint n d).weight (x,g) =
        ((q:ℝ)⁻¹)^n * ∏ e : Edge n,
          let p := (if x e.val.1 = x e.val.2 then a else b)/n
          if g e then p else 1-p) ∧
    S.r = lam ∧ lam⁻¹ ≤ S.threshold ∧ S.threshold < (lam^2)⁻¹ ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t)) ∧
      S.SymmetricOptimum t) ∧
    (0 < S.F d ↔ S.threshold < d) ∧ S.RecoveryAt d ∧
    (S.Mean d ↔ ∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧
      μ ≠ trivialLaw (Fin q) ∧ 0 ≤ S.Φ d μ) ∧
    (d < S.threshold → ∀ μ : Law (Fin q), S.Fixed d μ → μ ≠ trivialLaw (Fin q) → S.Φ d μ < 0) ∧
    (d = S.threshold →
      (∃ μ : Law (Fin q), Invariant μ ∧ S.Fixed d μ ∧ μ ≠ trivialLaw (Fin q) ∧ S.Φ d μ = 0) ∧
      ∀ μ : Law (Fin q), S.Fixed d μ → S.Φ d μ ≤ 0) := by
  let : NeZero q := ⟨by omega⟩
  let : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by simp;omega)
  let r : Rates := ⟨a,b,hb,hab⟩
  obtain ⟨hl,hu,hf,hp,hr,hm,hn,_⟩ := main q hq r
  have he := (original_rates q hq r).2.2.2.2.2.2.2.2
  refine ⟨?_,rfl,hl,hu,hf,hp,hr,hm,hn,he⟩
  intro n ha x g
  have hi := r.original (L := Fin q) (show r.a ≤ n from ha) x g
  rw [← r.sym_model q] at hi
  simp only [qreal,Fintype.card_fin] at hi
  exact hi

end Astra

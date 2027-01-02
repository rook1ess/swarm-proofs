module

public import Astra.Score
public import Astra.FiniteBounds

@[expose] public section
noncomputable section
namespace Astra.Model
open FiniteLaw Binary

variable {L : Type*} [Fintype L] (M : Model L) {n : ℕ} [NeZero n]
  {l h t : ℝ} (p : FiniteLaw (Labels n L))

def pairScore (i j : Fin n) := Λ (p.expect (fun x => M.kernel (x i) (x j)))
def jointEnergy := (uniform (Fin n)).expect
  (fun i => (uniform (Fin n)).expect (M.pairScore p i)) / 2

def graphD (t : ℝ) := divergence p (M.weights n) (t/n) / n
def graphSlope (t : ℝ) := gradient p (M.weights n) (t/n) / (n:ℝ)^2

def observe (t : ℝ) (f : FiniteLaw (Labels n L) → ℝ) :=
  (p.output (M.channel t)).expect (fun g => f (p.posterior (M.channel t) g))

def Limits (l h : ℝ) := ∀ a b, M.kernel a b ∈ Set.Icc l h

omit [NeZero n] in
theorem bounded_weights (hb : M.Limits l h) : ∀ (x : Labels n L) (e : Edge n),
    M.weights n x e ∈ Set.Icc l h := fun _ _ => hb _ _

omit [NeZero n] in
theorem pair_symm (i j : Fin n) : M.pairScore p i j = M.pairScore p j i := by
  unfold pairScore; congr 2; funext x; exact M.symmetric _ _

omit [NeZero n] in
theorem pair_cap (hb : M.Limits l h) (hh : 1 ≤ h) (i j : Fin n) :
    M.pairScore p i j ∈ Set.Icc 0 (4*h^2) := by
  have hp := p.expect_pos (fun x => M.positive (x i) (x j))
  have ht := p.expect_interval (fun x => hb (x i) (x j))
  exact ⟨Λ_nonneg hp,Λ_cap hh ⟨hp,by linarith [ht.2]⟩⟩

theorem diagonal_error (hb : M.Limits l h) (hh : 1 ≤ h) :
    |M.jointEnergy p - (∑ e, Binary.score p (M.weights n) e) / (n:ℝ)^2| ≤ 2*h^2/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let R := ∑ i, M.pairScore p i i
  have hp : 0 ≤ R := Finset.sum_nonneg fun i _ => (M.pair_cap p hb hh i i).1
  have hR : R ≤ n * (4*h^2) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (M.pair_cap p hb hh i i).2)
  have he : M.jointEnergy p - (∑ e, Binary.score p (M.weights n) e) / (n:ℝ)^2 = R/(2*(n:ℝ)^2) := by
    simp only [jointEnergy,expect_uniform,Fintype.card_fin,← Finset.sum_div]
    rw [edge_sum _ (M.pair_symm p)]
    change ((2*(∑ e, Binary.score p (M.weights n) e)+R)/n/n/2) - _ = _
    field_simp; ring
  rw [he,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hn]
  nlinarith [mul_le_mul_of_nonneg_right hR hn.le]

omit [NeZero n] in
theorem graph_deriv (s : Small (t/n) h) (hb : M.Limits l h) :
    HasDerivAt (M.graphD p) (M.graphSlope p t) t := by
  have hw : Bounded (M.weights n) h := fun _ _ => ⟨M.positive _ _,(hb _ _).2⟩
  have he := (divergence_deriv p s.domain (valid s hw)).comp t
    ((hasDerivAt_id' t).div_const (n:ℝ))
  convert he.div_const (n:ℝ) using 1 <;> try rfl
  unfold graphSlope; ring

theorem slope_error (s : Small (t/n) h) (hl : 0 < l) (hb : M.Limits l h) :
    |M.graphSlope p t - M.observe p t M.jointEnergy| ≤ (t*fee l h + 2*h^2)/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw := M.bounded_weights (n := n) hb
  let I := intensity p (M.weights n) (t/n)
  have h₁ : |M.graphSlope p t - I/(n:ℝ)^2| ≤ t*fee l h/n := by
    rw [graphSlope,← sub_div,abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (by positivity)]
    have hpos := mul_pos s.pos (fee_pos hl s.hpos)
    refine (gradient_error p s hl hw).trans ?_
    exact (mul_le_mul_of_nonneg_right (edge_count n) hpos.le).trans_eq (by ring)
  have h₂ : |M.observe p t M.jointEnergy - I/(n:ℝ)^2| ≤ 2*h^2/n := by
    unfold observe I intensity
    rw [M.channel_eq,← expect_div]
    unfold obsLaw Binary.post
    rw [← expect_sub]
    exact abs_expect_le _ fun _ => M.diagonal_error _ hb s.top
  rw [add_div]
  exact (abs_sub_le _ (I/(n:ℝ)^2) _).trans (add_le_add h₁ (by rwa [abs_sub_comm]))

end Astra.Model

module

public import Astra.PolynomialRead

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

variable {L : Type} [Fintype L] [Nontrivial L] {ι : Type*} {l : Filter ι}
    {E : ι → Evaluator L}

theorem normalize_vector (w : L → ℝ) :
    ∃ v : L → ℝ, (∀ i, |v i| ≤ 1) ∧ ∑ i, v i = 0 ∧
      ∃ a c : ℝ, ∀ i, w i = a*v i+c := by
  let c := (∑ i, w i)/qreal L
  let a := 1+∑ i, |w i-c|
  have ha : 0 < a := by unfold a; positivity
  refine ⟨fun i => (w i-c)/a,?_,?_,a,c,?_⟩
  · intro i
    rw [abs_div,abs_of_pos ha,div_le_one ha]
    exact (Finset.single_le_sum (f := fun j => |w j-c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  · rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change ((∑ i, w i)-qreal L*((∑ i, w i)/qreal L))/a = _
    rw [mul_div_cancel₀ _ (qpos L).ne',sub_self,zero_div]
  · intro i
    rw [mul_div_cancel₀ _ ha.ne',sub_add_cancel]

omit [Nontrivial L] in
theorem Fades.linear (hd : ∀ i, LinearEval (E i))
    (hc : ∀ a : L, Fades l E (fun u => u.val a)) (v : L → ℝ) :
    Fades l E (linearTest v) :=
  Fades.sum hd Finset.univ (fun i u => v i*u.val i)
    (fun i => continuous_const.mul (coord_cont i)) fun i _ => (hc i).scale hd (coord_cont i) _

omit [Nontrivial L] in
theorem Fades.affine_power (hd : ∀ i, LinearEval (E i)) {f : Msg L → ℝ}
    (hf : Continuous f) (h : ∀ k : ℕ, Fades l E (fun u => f u^k))
    (a c : ℝ) (n : ℕ) : Fades l E (fun u => (a*f u+c)^n) := by
  have he (u : Msg L) : (a*f u+c)^n =
      ∑ k ∈ Finset.range (n+1), (a^k*c^(n-k)*(n.choose k:ℝ)) * (f u)^k := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  simp_rw [he]
  exact Fades.sum hd _ (fun k u => (a^k*c^(n-k)*(n.choose k:ℝ)) * (f u)^k)
    (fun k => continuous_const.mul (hf.pow _)) fun k _ => (h k).scale hd (hf.pow _) _

structure Sym.Invisible (S : Sym L) (l : Filter ι) (E : ι → Evaluator L) : Prop where
  finite : ∀ i, Limited (E i)
  bound : ∀ i, SampleBound (E i) 1 S.testBase
  blind : S.Blind l E
  mass : Fades l E (fun _ => 1)
  first : ∀ a, Fades l E (fun u => u.val a)

theorem Sym.Invisible.powers {S : Sym L} (h : S.Invisible l E) (w : L → ℝ) (k : ℕ) :
    Fades l E (fun u => linearTest w u^k) := by
  obtain ⟨v,hv,hz,a,c,hw⟩ := normalize_vector w
  have hd i := (h.finite i).1
  have hp (j : ℕ) : Fades l E (fun u => linearTest v u^j) := by
    match j with
    | 0 => simpa only [pow_zero] using! h.mass
    | 1 => simpa only [pow_one] using! Fades.linear hd h.first v
    | m+2 => exact S.blind_power hv hz h.finite h.bound h.blind m
  rw [funext hw]
  simp_rw [linear_combo]
  exact Fades.affine_power hd (linear_cont v) hp a c k

end Astra

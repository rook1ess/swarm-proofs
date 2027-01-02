module

public import Astra.AllPowers

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

variable {L : Type} [Fintype L] {ι : Type*} {l : Filter ι}
    {E : ι → Evaluator L} {f : Msg L → ℝ}

def Mixed (l : Filter ι) (E : ι → Evaluator L) (f : Msg L → ℝ) :=
  ∀ (w : L → ℝ) (k : ℕ), Fades l E (fun u => f u*linearTest w u^k)

theorem Mixed.next (hd : ∀ i, LinearEval (E i)) (hf : Continuous f)
    (h : Mixed l E f) (b : L) : Mixed l E (fun u => f u*u.val b) := by
  classical
  intro w k
  let g (j : ℕ) (u : Msg L) := f u*(u.val b)^j*linearTest w u^(k+1-j)*((k+1).choose j:ℝ)
  have hc (j : ℕ) : Continuous (g j) :=
    ((hf.mul ((coord_cont b).pow j)).mul ((linear_cont w).pow _)).mul continuous_const
  let v (t : ℝ) (i : L) := w i+if i=b then t else 0
  have hv t (u : Msg L) : linearTest (v t) u = t*u.val b+linearTest w u := by
    simp [linearTest,v,add_mul,Finset.sum_add_distrib,ite_mul,add_comm]
  have he (t : ℝ) : (fun u => f u*linearTest (v t) u^(k+1)) =
      fun u => ∑ j ∈ Finset.range (k+2), t^j*g j u := by
    ext u
    rw [hv,add_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold g; rw [mul_pow]; ring
  have hl (t : ℝ) : Dies l (fun i => ∑ j ∈ Finset.range (k+2), t^j*E i (g j)) := by
    have hh := h (v t) (k+1)
    unfold Fades at hh
    rw [he] at hh
    convert hh using 1
    ext i
    rw [(hd i).sum (Finset.range (k+2)) (fun j u => t^j*g j u)
      (fun j => continuous_const.mul (hc j))]
    exact Finset.sum_congr rfl fun j _ => ((hd i).scale (hc j) _).symm
  have hh := dies_coeff _ (fun j i => E i (g j)) hl (j := 1) (by simp)
  apply Dies.strip (by positivity : ((k+1:ℕ):ℝ) ≠ 0)
  have hv' : Continuous (fun u : Msg L => f u*u.val b*linearTest w u^k) :=
    (hf.mul (coord_cont b)).mul ((linear_cont w).pow _)
  have he' : g 1 = fun u => (k+1:ℕ)*(f u*u.val b*linearTest w u^k) := by
    funext u; simp only [g,pow_one,Nat.choose_one_right,Nat.add_sub_cancel]; ring
  convert hh using 1
  ext i
  rw [he',(hd i).scale hv' _]

theorem Mixed.variable_test (hd : ∀ i, LinearEval (E i)) (hf : Continuous f)
    (h : Mixed l E f) (k : ℕ) (G : ι → Msg L → ℝ) (hg : ∀ i, SampleTest k (G i)) :
    Dies l (fun i => E i (fun u => f u*G i u)) := by
  induction k generalizing f G with
  | zero =>
    have he i : ∃ c, |c| ≤ 1 ∧ G i = fun _ => c := by
      generalize hv : G i = g
      have hi := hg i; rw [hv] at hi
      cases hi with
      | zero c hc => exact ⟨c,hc,rfl⟩
    choose c hc heq using he
    have hh : Dies l (fun i => E i f) := by
      simpa only [pow_zero,mul_one,Fades] using! h (fun _ => 0) 0
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with i hi
    rw [Real.dist_eq,sub_zero] at hi ⊢
    simp only [heq,mul_comm (f _) (c _),(hd i).scale hf _,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans_lt hi
  | succ k ih =>
    choose g ht he using fun i => (hg i).unpack
    let H i b (u : Msg L) := f u*u.val b*g i b u
    have hv (i : ι) : E i (fun u => f u*G i u) = ∑ b, E i (H i b) := by
      rw [← (hd i).sum _ (H i) (fun b => (hf.mul (coord_cont b)).mul (ht i b).cont)]
      congr 1; ext u
      simp only [he,Msg.dist,FiniteLaw.expect,Finset.mul_sum,H,mul_assoc]
    simp_rw [hv]
    exact Dies.sum (f := fun b i => E i (H i b)) _ fun b _ =>
      ih (hf.mul (coord_cont b)) (h.next hd hf b) (fun i => g i b) (fun i => ht i b)

theorem Sym.Invisible.test [Nontrivial L] {S : Sym L} (h : S.Invisible l E)
    (k : ℕ) (G : ι → Msg L → ℝ) (hg : ∀ i, SampleTest k (G i)) :
    Dies l (fun i => E i (G i)) := by
  have hx : Mixed l E (fun _ => 1) := fun w j => by simpa only [one_mul] using! h.powers w j
  simpa only [one_mul] using! hx.variable_test (fun i => (h.finite i).1) continuous_const k G hg

end Astra

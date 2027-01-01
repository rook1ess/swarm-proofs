module
public import Swarm.Grid

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} {L : Finset ℝ} {p q : Law ι}

theorem tail_cont (L : Finset ℝ) (s : ℝ) (e : ι × ι) :
    Continuous fun p : Law ι => tail L p s e := by
  unfold tail
  apply continuous_finsetSum
  intro h _
  split <;> fun_prop

theorem semi_closed (L : Finset ℝ) (s : ℝ) :
    IsClosed {p : Law ι | Semi (tail L p s)} := by
  have eq (x : Mat ι) : Semi x ↔ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ i, x (i,i) = 0) ∧
      (∀ i j, x (i,j) = x (j,i)) ∧ (∀ i j k, x (i,j) ≤ x (i,k) + x (k,j)) :=
    ⟨fun a => ⟨a.unit,a.diag,a.sym,a.tri⟩,fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩⟩
  simp only [eq,Set.ofPred_and,Set.ofPred_forall]
  have c := tail_cont (ι := ι) L s
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun e =>
      (isClosed_le continuous_const (c e)).inter (isClosed_le (c e) continuous_const)
  · exact isClosed_iInter fun i => isClosed_eq (c _) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (c _) (c _)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le (c _) ((c _).add (c _))

theorem feasible_closed (L : Finset ℝ) : IsClosed {p : Law ι | Feasible L p} := by
  have eq (p : Law ι) : Feasible L p ↔ (∀ e, ∀ h ∈ L, 0 ≤ p e h) ∧
      (∀ e, ∑ h ∈ L, p e h = 1) ∧ (∀ i j, ∀ h ∈ L, p (i,j) h = p (j,i) h) ∧
      (∀ s ∈ L, Semi (tail L p s)) :=
    ⟨fun a => ⟨a.nn,a.prob,a.sym,a.semi⟩,fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩⟩
  simp only [eq,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun e => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun e => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun s => isClosed_iInter fun _ => semi_closed L s

theorem Feasible.le_one (hp : Feasible L p) (e) (h) (hh : h ∈ L) : p e h ≤ 1 :=
  (single_le_sum (hp.nn e) hh).trans_eq (hp.prob e)

theorem Feasible.congr (hp : Feasible L p) (he : ∀ e, ∀ h ∈ L, q e h = p e h) :
    Feasible L q := by
  refine ⟨fun e h hh => (he e h hh).symm ▸ hp.nn e h hh,?_,?_,?_⟩
  · exact fun e => (sum_congr rfl (he e)).trans (hp.prob e)
  · intro i j h hh; rw [he _ h hh,he _ h hh,hp.sym _ _ _ hh]
  · intro s hs
    have eq : tail L q s = tail L p s := by
      funext e
      exact sum_congr rfl fun h hh => by rw [he e _ hh]
    rw [eq]; exact hp.semi _ hs

variable [Fintype ι]

/-- A real optimum exists, independently of any implementation of linear programming. -/
theorem optimal_exists (D : Mat ι) (hL : L.Nonempty) : ∃ p, Optimal L D p := by
  let S := Set.Icc (0 : Law ι) 1 ∩ {p | Feasible L p}
  have hc : IsCompact S := isCompact_Icc.inter_right (feasible_closed L)
  have hn : S.Nonempty := by
    let V : Mat ι := fun _ => L.min' hL
    have h : Strong V := ⟨fun _ _ => rfl,fun _ _ _ => le_max_left ..⟩
    refine ⟨atom V,⟨?_,?_⟩,atom_feasible h (fun _ => L.min'_mem hL) (fun _ => L.min'_le)⟩
    · intro e r; change 0 ≤ atom V e r; unfold atom; split <;> norm_num
    · intro e r; change atom V e r ≤ 1; unfold atom; split <;> norm_num
  have ct : Continuous (cost L D) := by unfold cost; fun_prop
  obtain ⟨p,hp,ho⟩ := hc.exists_isMinOn hn ct.continuousOn
  refine ⟨p,hp.2,fun q hq => ?_⟩
  let z : Law ι := fun e h => if h ∈ L then q e h else 0
  have he (e) (h) (hh : h ∈ L) : z e h = q e h := ite_eq_left hh
  have hz : z ∈ S := by
    refine ⟨⟨?_,?_⟩,hq.congr he⟩
    · intro e r
      change 0 ≤ z e r
      unfold z; split
      · exact hq.nn _ _ ‹_›
      · exact le_rfl
    · intro e r
      change z e r ≤ 1
      unfold z; split
      · exact hq.le_one _ _ ‹_›
      · norm_num
  refine (ho hz).trans_eq ?_
  exact sum_congr rfl fun e _ => sum_congr rfl fun h hh => by rw [he e h hh]

#print axioms optimal_exists
end Fit
end
end

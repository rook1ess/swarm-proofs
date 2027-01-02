module
public import Visibility.IncrementConstants

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [DecidableEq L] [Nonempty L] (H : Side L Y) {T U : ℝ}

include hd hw in
/-- Two-sided probe variance estimate on an actual simple graph. The history
has m earlier draws, each of the next two batches has k draws. Sampling is
independent with replacement and the position is observed. -/
theorem finite_increment (hT : 0 < T) (hU : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ T →
      ∀ m k : ℕ, 0 < k → (m:ℝ)/n ≤ U → (k:ℝ)/n ≤ U →
      let G := M.network sm (fun s j => (hw s j).2)
      let R := site (boost H) n
      let W := later G R m
      let L₀ := variation (M.iid n) W R k
      signalVariance (M.iid n) (later W R k) R ≤ C*(L₀^2 + (k+n*L₀)/(k:ℝ)^2) := by
  obtain ⟨a,B,ha,hB,h⟩ := band_exists (boost H) (2*b)
  obtain ⟨D,_,hD⟩ := (boost H).direct_bound
  let S := 4*(1+B/a)/(1/2)
  let K := networkCost T d b a B (Fintype.card L) * rankCost L
  let C := K+2*U*S
  let E := exp (2*D)
  let F := exp (U*E)
  let J := outputFactor T d b (F*F*F)
  have hp := zero_lt_one.trans_le hb
  have hp' : 0 < B := by linarith
  have hS : 0 ≤ S := by unfold S;positivity
  have hK : 0 ≤ K := by unfold K networkCost rankCost pairConstant;positivity
  have hC : 0 ≤ C := by unfold C;positivity
  have hE : 0 ≤ E := (exp_pos _).le
  have hF : 0 ≤ F := (exp_pos _).le
  have hJ : 0 < J := outputFactor_pos _ _ _ (by positivity)
  refine ⟨incrementConstant D C J,by unfold incrementConstant;positivity,?_⟩
  intro n _ t sm ht m k hk hm hk'
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm' := (div_le_iff₀ hn).mp hm
  have hh := (div_le_iff₀ hn).mp hk'
  have hmom := bounded_moments (boost H) hD
  have hed : Edits (copies (site (boost H) n) m) F := by
    apply (batch_edits (boost H) hmom hE m).weaken
    unfold F
    apply exp_le_exp.mpr
    rw [mul_comm (m:ℝ),mul_div_assoc,mul_comm U]
    exact mul_le_mul_of_nonneg_left hm hE
  have hv := two_batches M (boost H) hd sm hw hed hF ht hmom hE hk'
  have hc := budget_layers _ _ hU hS (boost_budget M hd sm hw H ht ha hB h)
    (boost_self H n ha h) hm' hh
  exact budget_scaled _ _ _ hk hC hJ.le hc.1 hc.2 hv.1 hv.2
    (fun x y => by rw [direct_site];exact hD _ _)

end MarkFlow
end Visibility

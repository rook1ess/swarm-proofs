module
public import Visibility.ColumnBudget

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

universe u

include hd hw in
theorem marked_gates {J₀ : ℝ} (h₀ : 0 ≤ J₀) (hT : 0 < T) (hU : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ T →
      ∀ {A : Type u} [Fintype A] (S₀ : Side L A), MomentBound S₀ J₀ →
      ∀ p : ℝ, ∀ hp : p ∈ Set.Ioo (0:ℝ) 1, ∀ m k : ℕ, 0 < k →
      m*p/n ≤ U → k*p/n ≤ U →
      let G := baseData M S₀ sm (fun s j => (hw s j).2)
      let V := site (boost H) n
      let R := gate V hp
      let W := later G R m
      let L₀ := trialGap (M.iid n) W V R k
      signalVariance (M.iid n) (later W R k) V ≤ C*(L₀^2+(k*p+n*L₀)/(k*p)^2) := by
  obtain ⟨a₀,B,ha₀,hB,h'⟩ := band_exists (boost H) (2*b)
  let a := min a₀ 1
  have ha : 0 < a := lt_min ha₀ one_pos
  have h : Band (boost H) a B := fun y x =>
    ⟨(min_le_left _ _).trans (h' y x).1,(h' y x).2⟩
  obtain ⟨D,_,hD⟩ := (boost H).direct_bound
  let S := 4*(1+B/a)/(1/2)
  let K := baseConstant L T d b J₀ a B
  let C := K+2*U*S
  let E := exp (2*D)
  let F := exp (U*E)
  let J := threeFactor (2*graphMoment T d b+graphMoment T d b*J₀) F
  have hb' : 1 ≤ B := by linarith
  have hp := zero_lt_one.trans_le hb
  have hp' := zero_lt_one.trans_le hb'
  have hS : 0 ≤ S := by unfold S;positivity
  have hK : 0 ≤ K := by
    unfold K baseConstant networkCost rankCost pairConstant driftFactor historyFactor retention
    positivity
  have hC : 0 ≤ C := by unfold C;positivity
  have hE : 0 ≤ E := (exp_pos _).le
  have hF : 0 ≤ F := (exp_pos _).le
  have hG : 0 ≤ 2*graphMoment T d b+graphMoment T d b*J₀ := by unfold graphMoment;positivity
  have hJ : 0 < J := threeFactor_pos hG hF
  refine ⟨incrementConstant D C J,by unfold incrementConstant;positivity,?_⟩
  intro n _ t sm ht A _ S₀ hS₀ p hP m k hk hm hk'
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let G := baseData M S₀ sm (fun s j => (hw s j).2)
  let V := site (boost H) n
  let R := gate V hP
  have hs : Budget R R S := own_budget _ ha
    (gate_band _ hP (min_le_right _ _) hb' (band_site h _)) (by norm_num)
    (gate_retains _ hP (boost_retains H n))
  have hg : Budget G R (K/p*n) := base_budget M hd sm hw H S₀ hP ht hT ha hB h hS₀ h₀
  have hmom := bounded_moments (boost H) hD
  have h₁ : Edits (copies R m) F := gated_batch hP (boost H) hmom hE hm
  have h₂ : Edits (copies R k) F := gated_batch hP (boost H) hmom hE hk'
  have hc := rare_layers G R hP hU hS hg hs ((div_le_iff₀ hn).mp hm) ((div_le_iff₀ hn).mp hk')
  have hgm := base_gram M hd sm hw S₀ ht hS₀ h₀
  have hv := both_projection M hgm hG h₁ h₂ hF
  exact gate_variance (M.iid n) (later G R m) V hP hk hC hJ.le hc.1 hc.2 hv.1 hv.2
    (fun x y => by rw [direct_site];exact hD _ _)

end MarkFlow
end Visibility

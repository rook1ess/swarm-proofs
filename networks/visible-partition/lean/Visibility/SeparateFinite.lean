module
public import Astra.FiniteLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {I K : Type*} [Fintype K]

def combine (w c : K → ℝ) := ∑ i, w i*c i

/-- One coefficient vector simultaneously avoids a finite collection of
proper hyperplanes, with coordinates in the unit interval. -/
theorem combine_ne (S : Finset I) (w : I → K → ℝ)
    (hw : ∀ i ∈ S, ∃ j, w i j ≠ 0) :
    ∃ c : K → ℝ, (∀ k, c k ∈ Set.Icc (0:ℝ) 1) ∧ ∀ i ∈ S, combine (w i) c ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨c,hc,hs⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    by_cases ha : combine (w a) c = 0
    · obtain ⟨j,hj⟩ := hw a (Finset.mem_insert_self _ _)
      let d := fun (x : ℝ) k => (1-x)*c k + x*(if j = k then 1 else 0)
      have hd (i : I) (x : ℝ) : combine (w i) (d x) = (1-x)*combine (w i) c + x*w i j := by
        simp [combine,d,mul_add,mul_ite,Finset.sum_add_distrib,Finset.mul_sum,mul_comm,mul_assoc]
      have h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i ∈ S, combine (w i) (d x) ≠ 0 := by
        apply S.eventually_all.mpr
        intro i hi
        simp only [hd]
        have ht : Continuous (fun x : ℝ => (1-x)*combine (w i) c + x*w i j) := by fun_prop
        exact ht.continuousAt.tendsto.eventually_ne (by simpa using hs i hi)
      have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
      obtain ⟨x,hx,hx',hx''⟩ := (hp.and (((eventually_lt_nhds zero_lt_one).and h).filter_mono
        nhdsWithin_le_nhds)).exists
      refine ⟨d x,fun k => ?_,fun i hi => ?_⟩
      · obtain ⟨h₁,h₂⟩ := hc k
        have hl := mul_nonneg (sub_nonneg.mpr hx'.le) h₁
        have hu := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx'.le)
        unfold d
        split <;> constructor <;> linarith
      · rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [hd,ha,mul_zero,zero_add]
          exact mul_ne_zero hx.ne' hj
        · exact hx'' _ hi
    · exact ⟨c,hc,fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e.symm ▸ ha) (hs i)⟩

variable [Fintype I]

def moment (w x : I → ℝ) (k : ℕ) := ∑ i, w i*(x i)^k

theorem isolate_moment (x : I → ℝ) (a : ℝ) (S : Finset I) (w : I → ℝ)
    (h : ∀ k : ℕ, k ≤ S.card → moment w x k = 0)
    (hs : ∀ i, x i ≠ a → i ∉ S → w i = 0) :
    ∑ i, (if x i = a then w i else 0) = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty =>
    apply Eq.trans _ (h 0 (Nat.zero_le _))
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : x i = a
    · simp [he]
    · simp [he,hs i he (by simp)]
  | @insert b S hb ih =>
    rw [Finset.card_insert_of_notMem hb] at h
    by_cases hx : x b = a
    · apply ih w (fun k hk => h k (by omega))
      intro i hi hi'
      exact hs i hi (by simp [hi',show i ≠ b from fun he => hi (he ▸ hx)])
    let v := fun i => w i * (x i - x b)
    have hv : ∀ k, k ≤ S.card → moment v x k = 0 := by
      intro k hk
      have he : moment w x (k+1) - x b * moment w x k = 0 := by
        rw [h (k+1) (by omega),h k (by omega),mul_zero,sub_zero]
      apply Eq.trans _ he
      rw [moment,moment,moment,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold v; rw [pow_succ]; ring
    have hz := ih v hv (fun i hi hi' => by
      by_cases e : i = b
      · simp [v,e]
      · simp [v,hs i hi (by simp [hi',e])])
    apply (mul_eq_zero.mp (show (∑ i, if x i = a then w i else 0)*(a-x b) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr (Ne.symm hx))
    apply Eq.trans _ hz
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : x i = a <;> simp [he,v]

end ScoreTest
end Visibility

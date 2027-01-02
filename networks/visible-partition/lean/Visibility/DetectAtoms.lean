module
public import Visibility.MomentResidual
public import Visibility.Recovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open ScoreTest
variable {L : Type*} [Fintype L] {j : ℕ} {x : L → ℝ} {d τ : ℝ}

def Apart (x : L → ℝ) (k : ℕ) (d : ℝ) :=
  ∃ a : Fin k → L, ∀ i l, i ≠ l → d ≤ |x (a i) - x (a l)|

theorem uncovered {z : Fin (j+1) → ℝ}
    (h : ∀ i l, i ≠ l → d ≤ |z i-z l|) (v : Fin j → ℝ) :
    ∃ i, ∀ l, d/2 ≤ |z i - v l| := by
  by_contra! hn
  choose f hf using hn
  have hi : Function.Injective f := by
    intro i l he
    by_contra hne
    have ha := abs_sub_le (z i) (v (f i)) (z l)
    rw [abs_sub_comm (v (f i)) (z l),he] at ha
    have hb := hf i
    rw [he] at hb
    linarith [h i l hne,hf l]
  have hc := Fintype.card_le_of_injective _ hi
  simp at hc

theorem apart_detects (P : FiniteLaw L) {p : ℝ} (hp : ∀ a, p ≤ P.weight a)
    (hd : 0 < d) (ha : Apart x (j+1) d) :
    detects j (p * ((d/2)^2)^j) (moment P.weight x) := by
  obtain ⟨a,ha⟩ := ha
  intro v _
  obtain ⟨i,hi⟩ := uncovered (z := x ∘ a) ha v
  rw [residual_eq]
  simp only [pow_zero,mul_one]
  apply le_trans _ (Finset.single_le_sum (f := fun c => P.weight c * ∏ l, (x c-v l)^2)
    (fun c _ => mul_nonneg (P.nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_univ (a i)))
  apply mul_le_mul (hp _) _ (by positivity) (P.nonneg _)
  have hh (l : Fin j) : (d/2)^2 ≤ (x (a i)-v l)^2 := by
    simpa only [sq_abs,Function.comp_apply] using pow_le_pow_left₀ (half_pos hd).le (hi l) 2
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun l _ => sq_nonneg _) (fun l _ => hh l)

theorem detects_uncovered (P : FiniteLaw L) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (h : detects j τ (moment P.weight x)) (v : Fin j → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    ∃ a, ∀ i, τ ≤ |x a-v i| := by
  have : Nonempty L := by
    by_contra! he
    have := P.total
    simp at this
  have he := h v hv
  rw [residual_eq] at he
  simp only [pow_zero,mul_one] at he
  obtain ⟨a,ha⟩ := P.expect_le_max (fun b => ∏ i, (x b - v i)^2)
  refine ⟨a,fun i => (he.trans ha).trans ?_⟩
  have hb (k) : |x a-v k| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hx a).1,(hv k).2],by linarith [(hx a).2,(hv k).1]⟩
  have hu (k) : (x a-v k)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb k)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_of_le_one_right (sq_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => sq_nonneg _) (fun k _ => hu k))).trans ?_
  rw [← sq_abs,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb i)

theorem detects_apart (P : FiniteLaw L) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (h : detects j τ (moment P.weight x)) (k : ℕ) (hk : k ≤ j+1) : Apart x k τ := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    let e := Fin.castLE (show k ≤ j by omega)
    have hi : Function.Injective e := Fin.castLE_injective _
    let v := Function.extend e (x ∘ a) (fun _ => 0)
    have hv (i : Fin j) : v i ∈ Set.Icc (0:ℝ) 1 := by
      unfold v Function.extend
      split
      · exact hx _
      · exact ⟨le_rfl,zero_le_one⟩
    obtain ⟨b,hb⟩ := detects_uncovered P hx h v hv
    have he (i : Fin k) : τ ≤ |x b - x (a i)| := by
      have hh : v (e i) = x (a i) := congrFun (Function.extend_comp hi (x ∘ a) (fun _ => 0)) i
      simpa only [hh] using hb (e i)
    refine ⟨Fin.cons b a,?_⟩
    intro i l hil
    cases i using Fin.cases <;> cases l using Fin.cases
    · exact (hil rfl).elim
    · simpa using he _
    · rw [abs_sub_comm]; simpa using he _
    · simpa using ha _ _ (fun he => hil (congrArg Fin.succ he))

end Net
end Visibility

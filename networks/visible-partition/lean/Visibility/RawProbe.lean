module
public import Visibility.CoverDerivative

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def raw (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) : C(Msg L,ℝ) :=
  (∏ i, position (x i)) * reciprocal hd g ^ (k-1)

theorem atom_raw (hd : 0 < d) (hg : Box d b g) (x : Fin (k+1) → L) :
    atom hd g x = (∏ i, g (x i)) • raw hd g x := by
  have hi := price_inverse hd (g := g) (fun i => (half_le_self hd.le).trans (hg i).1)
  rw [atom_product]
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    raw,Nat.add_sub_cancel]
  have he : (∏ i, g (x i) • position (x i)) = (∏ i, g (x i)) • ∏ i, position (x i) := by
    ext u
    simp only [ContinuousMap.smul_apply,ContinuousMap.prod_apply,smul_eq_mul,
      Finset.prod_mul_distrib]
  rw [he,pow_succ,smul_mul_assoc,mul_smul_comm,mul_comm _ (reciprocal hd g),← mul_assoc,mul_mul_mul_comm,hi,one_mul]

theorem raw_bound (D : Dual L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g)
    (x : Fin (k+1) → L) :
    |D (raw hd g x)| ≤ (r^(k+1)/d^(k+1))*radius D hd b r := by
  have h₁ : d^(k+1) ≤ ∏ i, g (x i) := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hd.le) (fun i _ => (hg (x i)).1)
  have h₂ : |D (atom hd g x)| ≤ sheet D hd g (k+1) :=
    Finset.single_le_sum (f := fun y => |D (atom hd g y)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [atom_raw hd hg,map_smul,smul_eq_mul,abs_mul,abs_of_pos ((pow_pos hd _).trans_le h₁)] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),mul_comm (r^_)]
  exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (h₂.trans (sheet_peak D hd hb hr hg _))

def headLabel (a : L) (x : Fin k → L) : Fin (k+1) → L := Fin.cons a x

theorem raw_more (hd : 0 < d) (g : L → ℝ) (a : L) (x : Fin (k+1) → L) :
    raw hd g (headLabel a x) = position a * raw hd g x * reciprocal hd g := by
  rw [raw,raw,Fin.prod_univ_succ]
  simp only [headLabel,Fin.cons_zero,Fin.cons_succ,Nat.add_sub_cancel,pow_succ]
  ring

variable [DecidableEq L]

omit [Fintype L] in
theorem path_range (hb : d < b) (hg : Box d b g) (j : L) :
    ∃ c a : ℝ, c ≠ 0 ∧ 0 < a ∧ ∀ s ∈ Set.Icc (0:ℝ) a, Box d b (along g j c s) := by
  by_cases h : g j < b
  · refine ⟨1,b-g j,one_ne_zero,sub_pos.mpr h,?_⟩
    intro s hs i
    by_cases e : i = j
    · subst i; simp [along]; constructor <;> linarith [(hg j).1,hs.1,hs.2]
    · simpa [along,e] using hg i
  · have he := (hg j).2.antisymm (le_of_not_gt h)
    refine ⟨-1,b-d,by norm_num,sub_pos.mpr hb,?_⟩
    intro s hs i
    by_cases e : i = j
    · subst i; simp [along]; constructor <;> linarith [hs.1,hs.2]
    · simpa [along,e] using hg i

theorem price_dir (j : L) (c : ℝ) :
    price (fun a => if a = j then c else 0) = c • position j := by
  ext u
  simp [price,linearTest,position]

end ReplicaMetric
end Visibility

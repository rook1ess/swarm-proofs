module

public import Astra.RadiusData

@[expose] public section
noncomputable section
namespace Astra.Scheme
open MeasureTheory FiniteLaw

abbrev Code (L : Type) (M : ℕ) := L → Fin (M+1)

variable {L : Type} [Fintype L] [Nonempty L] {M : ℕ} [NeZero M]

def encode (M : ℕ) (x : Msg L) : Code L M := fun i =>
  ⟨⌊M*x.val i⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (component_range x i).2))⟩

def part (b : Code L M) (i : L) : ℝ := ((b i).val : ℝ) / (M:ℝ)
def volume (b : Code L M) : ℝ := ∑ i, part b i

def decode (b : Code L M) : Msg L :=
  if h : 0 < volume b then
    ⟨fun i => part b i/volume b,fun i => div_nonneg (by unfold part; positivity) h.le,
      by rw [← Finset.sum_div]; exact div_self h.ne'⟩
  else origin L

omit [Nonempty L] [NeZero M] in
theorem volume_pos (b : Code L M) : 0 ≤ volume b :=
  Finset.sum_nonneg fun _ _ => by unfold part; positivity

omit [NeZero M] in
theorem volume_decode (b : Code L M) (i : L) :
    volume b*(decode b).val i = part b i := by
  by_cases h : 0 < volume b
  · rw [decode,dite_eq_left h]
    exact mul_div_cancel₀ _ h.ne'
  have he := le_antisymm (le_of_not_gt h) (volume_pos b)
  have hh : part b i ≤ volume b :=
    Finset.single_le_sum (f := part b) (fun _ _ => by unfold part; positivity) (Finset.mem_univ i)
  rw [he,zero_mul]
  exact le_antisymm (by unfold part; positivity) (hh.trans_eq he)

omit [Nonempty L] in
theorem part_control (x : Msg L) (i : L) :
    part (encode M x) i ≤ x.val i ∧ x.val i-part (encode M x) i ≤ 1/(M:ℝ) := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  change (⌊(M:ℝ)*x.val i⌋₊:ℝ)/M ≤ _ ∧ _-(⌊(M:ℝ)*x.val i⌋₊:ℝ)/M ≤ _
  constructor
  · rw [div_le_iff₀ hp,mul_comm (x.val i) (M:ℝ)]
    exact Nat.floor_le (mul_nonneg hp.le (x.property.1 i))
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith only [Nat.lt_floor_add_one ((M:ℝ)*x.val i)]

omit [Nonempty L] in
theorem volume_bounds (M : ℕ) [NeZero M] (x : Msg L) :
    volume (encode M x) ≤ 1 ∧ 1-volume (encode M x) ≤ qreal L/M := by
  constructor
  · exact (Finset.sum_le_sum (fun i _ => (part_control (M := M) x i).1)).trans_eq x.property.2
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (part_control (M := M) x i).2
  rw [Finset.sum_sub_distrib,x.property.2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at hh
  exact hh

theorem decode_near (M : ℕ) [NeZero M] (x : Msg L) (i : L) :
    |x.val i-(decode (encode M x)).val i| ≤ (1+qreal L)/M := by
  let b := encode M x
  have h₁ := part_control (M := M) x i
  have h₂ := volume_bounds M x
  have hh : (decode b).val i-part b i = (1-volume b)*(decode b).val i := by
    rw [sub_mul,one_mul,volume_decode]
  have he := mul_nonneg (sub_nonneg.mpr h₂.1) (component_range (decode b) i).1
  have hu := mul_le_of_le_one_right (sub_nonneg.mpr h₂.1) (component_range (decode b) i).2
  rw [abs_le,add_div]
  change _ ≤ x.val i-(decode b).val i ∧ x.val i-(decode b).val i ≤ _
  change part b i ≤ _ ∧ _-part b i ≤ _ at h₁
  change volume b ≤ _ ∧ _-volume b ≤ _ at h₂
  change 0 ≤ (1-volume b)*(decode b).val i at he
  change (1-volume b)*(decode b).val i ≤ 1-volume b at hu
  have := qpos L
  constructor <;> linarith only [h₁.1,h₁.2,h₂.2,he,hu,hh,
    (show (0:ℝ) ≤ 1/M by positivity),(show 0 ≤ qreal L/M by positivity)]

end Astra.Scheme

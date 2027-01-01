module
public import Swarm.Scale

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def inputBits (D : Data ι) := encodingBits (edges ι) D
def W (D : Data ι) := denom (edges ι) D
def M (D : Data ι) : ℕ := 2 ^ (2 * inputBits D)

theorem W_pos (D : Data ι) : 0 < W D := denom_pos ..
theorem W_le (D : Data ι) : W D ≤ M D :=
  (denom_bound ..).trans (Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega))

theorem base_fit (D : Data ι) (v) (hv : v ∈ base D) : Fits (W D) (M D) v := by
  unfold base at hv
  split at hv
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    rcases max_choice 0 (D e) with h | h
    · rw [h]; exact Fits.zero ..
    · rw [h]; exact fits_common _ _ _ he
  · rw [mem_singleton.mp hv]; exact Fits.zero ..

theorem pad_fit (D : Data ι) (e) : Fits (W D) (M D) (padded D e) := by
  unfold padded
  split
  · exact base_fit _ _ (min'_mem _ _)
  · split
    · exact fits_common _ _ _ (by simp [edges,‹e.1 < e.2›])
    · exact fits_common _ _ _ (by simp [edges]; grind)

theorem grid_fit (D : Data ι) (v) (hv : v ∈ grid D) :
    Fits (20 * W D) (20 * M D) v := by
  rcases (mesh_iff _ _).mp hv with hm | ⟨l,r,hg,k,hk,rfl⟩
  · exact (base_fit _ _ hm).enlarge _
  obtain ⟨hl,hr,_⟩ := gap_mem.mp hg
  exact (base_fit _ _ hl).tick_bound (base_fit _ _ hr) ((mem_Icc.mp hk).2.trans (by decide))

theorem grid_bits (D : Data ι) (v) (hv : v ∈ grid D) : Bits (2 * inputBits D + 5) v := by
  have h : 20 * M D < 2 ^ (2 * inputBits D + 5) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 20 < 2 ^ 5) (by unfold M; positivity)
  exact (grid_fit D v hv).bits (Nat.mul_pos (by decide) (W_pos _)) h
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (W_le D)) h)

theorem obj_fit (D : Data ι) (e) (v) (hv : v ∈ grid D) :
    Fits ((20 * W D)^2) ((40 * M D)^2) ((v - padded D e)^2) := by
  have h := (grid_fit D v hv).sub ((pad_fit D e).enlarge 20)
  rw [show 20*M D + 20*M D = 40*M D by omega] at h
  exact h.sq

theorem obj_bits (D : Data ι) (e) (v) (hv : v ∈ grid D) :
    Bits (4 * inputBits D + 11) ((v - padded D e)^2) := by
  have h : (40 * M D)^2 < 2 ^ (4 * inputBits D + 11) := by
    unfold M
    rw [mul_pow,← pow_mul,show 2*inputBits D*2 = 4*inputBits D by ring,pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 40^2 < 2^11) (by positivity)
  have h' : 20 * W D ≤ 40 * M D := Nat.mul_le_mul (by decide) (W_le D)
  exact (obj_fit D e v hv).bits (by have := W_pos D; positivity) h
    (lt_of_le_of_lt (Nat.pow_le_pow_left h' _) h)

/-- Every off-diagonal value produced by the exact executable has input-linear bit size. -/
theorem fit_bits (D : Data ι) (e : ι × ι) : Bits (2 * inputBits D + 5) (fit D e) := by
  obtain ⟨i,j⟩ := e
  by_cases h : i = j
  · subst j
    have h₀ := (fit_800 D).2.ultra.diag i
    have hh : fit D (i,i) = 0 := by exact_mod_cast (show (fit D (i,i):ℝ) = 0 from h₀)
    rw [hh]
    apply (Fits.zero 1 0).bits (by decide) (by positivity)
    exact one_lt_pow₀ (by decide) (by omega)
  · have he := (fit_800 D).2.height i j h
    rw [lift_grid] at he
    exact grid_bits _ _ ((mem_lift ..).mp he)

#print axioms grid_bits
#print axioms obj_bits
#print axioms fit_bits
end Fit.Rational
end

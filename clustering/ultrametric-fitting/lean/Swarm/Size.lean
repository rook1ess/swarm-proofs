module
public import Swarm.ActiveSystem

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- A loose polynomial in n (points), H (levels) and B (input magnitude bits). -/
def polyBits (n H B : ℕ) :=
  solutionBits (n^2*(2+H*2) + H*(n*2+n^3) + 1) (n^2*H+1) (n^2*H+3*H+3+(4*B+11))

def bitCap (D : Data ι) := polyBits (Fintype.card ι) (grid D).card (inputBits D)
def reference (D : Data ι) := plan solve (padded D) (grid D)

theorem table_size (D : Data ι) :
    ∃ w : ℕ, 0 < w ∧ w < 2 ^ bitCap D ∧
      ∀ e, ∀ h ∈ grid D, Fits w (2 ^ bitCap D - 1) (reference D e h) := by
  let L := grid D
  let E := padded D
  let R := rows E L
  let S := vars ι L
  let z := solve none (keys ι L) R
  have hL : L.Nonempty := (base_ne D).mono (mesh_sub _)
  have hp := (plan_optimal solve_exact E L hL).1
  let p := liftP (plan solve E L)
  let y : Var ι → ℝ := fun i => match i with
    | none => cost (liftSet L) (reals E) p
    | some (e,h) => p e h
  have hy : Links L y p := fun _ _ _ => rfl
  have hv := (encoding E hy).mpr ⟨hp,le_rfl⟩
  have ha : Valid S R (realX z) := (solve_spec (t := none) (keys ι L) R y
    (keys_no L) (List.nodup_dedup _) hv).1
  have he : Vertex S R (realX z) :=
    solve_vertex (t := none) _ _ (keys_no L) (List.nodup_dedup _) ha
  obtain ⟨hd,hs,hn⟩ := scale_info D
  have h₀ : scaleD D ≤ 2 ^ widthD D := hs.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < factor D by unfold factor; omega)).trans hn.le)
  obtain ⟨w,hw,hb,hf⟩ := vertex_size hd h₀ (all_rows_bound D) he
  have hl : solutionBits R.length S.card (widthD D) ≤ bitCap D := by
    unfold R S E L bitCap polyBits solutionBits
    rw [num_rows]
    unfold widthD factor
    gcongr <;> exact num_vars _
  have hle := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hl
  refine ⟨w,hw,hb.trans_le hle,fun e h hh => ?_⟩
  exact (hf (some (e,h)) ((mem_vars ..).mpr hh)).weaken (Nat.sub_le_sub_right hle 1)

theorem plan_bits (D : Data ι) (e) (h) (hh : h ∈ grid D) :
    Bits (bitCap D) (reference D e h) := by
  obtain ⟨w,hw,hb,hf⟩ := table_size D
  exact (hf _ _ hh).bits hw (by omega) hb

theorem plan_total_bits (D : Data ι) :
    planBits (grid D) (reference D) ≤ Fintype.card ι ^ 2 * (grid D).card * (2 * bitCap D) := by
  have h : (positions (grid D) ι).card = Fintype.card ι ^ 2 * (grid D).card := by
    simp [positions,sq]
  rw [← h]
  unfold planBits encodingBits
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  have e := plan_bits D i.1 i.2 (mem_product.mp hi).2
  rw [two_mul]
  exact Nat.add_le_add e.1 e.2

/-- A bound in input parameters for the actual rectangle sums of the reference plan.
Lists can be prefixes of clusters. No bound on the elimination intermediates is asserted. -/
theorem merge_bits (D : Data ι) (s : ℚ) (a b : List ι)
    (ha : a.length ≤ Fintype.card ι) (hb : b.length ≤ Fintype.card ι) :
    Bits (bitCap D + Fintype.card ι ^ 2 * (grid D).card + 1)
      (rectQ a b (sep (grid D) (reference D) s)) := by
  obtain ⟨w,hw,hc,hf⟩ := table_size D
  have h (e) : Fits w ((grid D).card * 2 ^ bitCap D) (sep (grid D) (reference D) s e) := by
    apply fits_sum
    intro i hi
    split
    · exact (hf _ _ hi).weaken (Nat.sub_le ..)
    · exact Fits.zero ..
  let m := Fintype.card ι ^ 2 * (grid D).card
  have g : Fits w (m * 2 ^ bitCap D) (rectQ a b (sep (grid D) (reference D) s)) := by
    refine Fits.weaken (fits_list _ _ fun i => fits_list _ _ fun j => h (i,j)) ?_
    unfold m
    rw [pow_two,mul_assoc (Fintype.card ι * _),mul_assoc]
    gcongr
  refine g.bits hw ?_ ?_
  · rw [add_assoc,pow_add,mul_comm]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    exact lt_of_lt_of_le (show m < 2^m from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · exact hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms table_size
#print axioms plan_total_bits
#print axioms merge_bits
end Fit.Rational
end

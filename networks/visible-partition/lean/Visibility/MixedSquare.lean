module
public import Visibility.MixtureMinor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

variable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)


theorem cross_square (p : Children L k) (r v a : Msg L) (i : L) :
    (value M p (vertex i) v * value M p r a - value M p (vertex i) a * value M p r v)^2 ≤
      sumEnergy M p * (total M p)^3 := by
  rw [mul_comm (value M p (vertex i) v),mul_comm (value M p (vertex i) a),
    ← mix_row M p a r,← mix_row M p v r,mix_combination]
  apply mix_square
  intro j
  change (value M p (vertex j) a * value M p (vertex i) v -
    value M p (vertex j) v * value M p (vertex i) a)^2 ≤ _
  rw [mul_comm (value M p (vertex j) a),← column_mix M p (vertex i) v,
    ← column_mix M p (vertex j) v,mix_combination]
  apply mix_square
  intro s
  rw [mul_comm _ (value M p (vertex j) a),mul_comm _ (value M p (vertex i) a),
    ← column_mix M p (vertex j) a,← column_mix M p (vertex i) a,mix_combination]
  apply mix_square
  intro l
  rw [mul_comm (value M p (vertex i) (vertex l))]
  exact minor_square M p (j,i) (l,s)

theorem scaled_KL {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    y * intensityKL (x/y) (a/b) ≤ (x*b - y*a)^2/(y*a*b) := by
  apply (mul_le_mul_of_nonneg_left (KL_upper (div_pos hx hy) (div_pos ha hb)) hy.le).trans_eq
  field_simp

include hd hw in
theorem triple_bound (p : Children L k) (r v a : Msg L) (i : L) :
    (total M p)^3 ≤ (sizeFactor L d b)^3 *
      (value M p (vertex i) a * value M p r v * value M p r a) := by
  have h₁ := total_bound M hd hw p (vertex i) a
  have h₂ := total_bound M hd hw p r v
  have h₃ := total_bound M hd hw p r a
  have h := (total_pos M p).le
  calc
    _ = total M p * total M p * total M p := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ h (h.trans h₁)) h₃ h
      (mul_nonneg (h.trans h₁) (h.trans h₂))
    _ = _ := by ring

end Walk
end Visibility

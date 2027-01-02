module

public import Astra.PeakProbe

@[expose] public section
noncomputable section
namespace Astra.Comp.Side
open Grid Supply Binary Filter Topology FiniteLaw

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] {S : Sym L}
  {n m j : ℕ} [NeZero n] [NeZero m] {T R K t M C : ℝ}
variable {a : Side} {x : State S n}

def excludes (S : Sym L) (T K : ℝ) :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m] {R t : ℝ} {x : State S n} {a : Side} {j : ℕ},
    Peak a x m T R K j t → False

theorem no_peak (S : Sym L) (hT : 0 ≤ T) : ∃ K : ℝ, 0 < K ∧ excludes S T K := by
  have hm : 0 < room T := by unfold room; positivity
  obtain ⟨C,hC,hc⟩ := S.graph_core hm.le
  obtain ⟨D,hD,hd⟩ := read_bound hT hc hC.le
  obtain ⟨P,hP,hp⟩ := S.probe_separation hm
  obtain ⟨V,hV,hv⟩ := S.chain_variance
  let A := allowance S T C
  let B := probeCharge A C D (S.noiseLip (room T)) P
  let W := 6*(2*B+3*(V*A+1)+3*gapCost S.markBound*A+3*A+4*guardCost S T*A)
  let H := 8*guardCost S T+A+W+(V*A+1)
  have hA : 0 < A := allowance_pos S hT hC.le
  have hB : 0 < B := probeCharge_pos hC.le hD.le hA.le (noiseLip_pos S hm.le) hP.le
  have h₁ := gapCost_pos S
  have h₂ := guard_pos S hT
  have hW : 0 < W := by unfold W; positivity
  have hH : 0 < H := by unfold H; positivity
  have hVA := mul_pos hV hA
  have hwall : 8*guardCost S T ≤ H := by unfold H; linarith
  have ht : A ≤ H := by unfold H; linarith
  have hw : W ≤ H := by unfold H; linarith
  have hs : V*A ≤ H^2 := by
    have he : V*A+1 ≤ H := by unfold H; linarith
    nlinarith only [he,sq_nonneg H]
  obtain ⟨K,hK,hk⟩ := Width.exclusion S.markBound_pos.le hH (S.varianceCost_pos hm.le).le
  refine ⟨max K (startCost S T),hK.trans_le (le_max_left _ _),?_⟩
  intro n m _ _ R t x a j h
  have hl := le_max_right K (startCost S T)
  obtain ⟨w,h₀,he⟩ := h.normalized
  have r : h.Parts A w := h.parts hl hc hC.le he
  have hu := r.probe hl hA.le hC.le hc hD.le hd hP.le hp
  have hi := r.velocity hl hA.le h₀ hV.le hv hu
  refine hk (le_max_left _ _) h.root (h.wide hl) h.grid h₀
    (a.shape x h.small h.time.1.le) (a.flip.shape x h.small h.time.1.le)
    (h.touch hwall) (r.time.trans (mul_le_mul_of_nonneg_right ht (by positivity)))
    (hi.trans (mul_le_mul_of_nonneg_right hw (by positivity))) ?_ ?_
  · rw [mul_pow,← pow_mul]
    exact (r.scatter hV.le hv).trans (mul_le_mul_of_nonneg_right hs (by positivity))
  intro k hk' hj
  have he' := le_mul_of_one_le_left (show 0 ≤ w^8 by positivity) (limit_one S)
  rw [← he] at he'
  exact he'.trans (h.expenditure k hk' hj)

end Astra.Comp.Side

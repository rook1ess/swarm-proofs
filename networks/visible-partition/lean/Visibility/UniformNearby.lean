module
public import Visibility.NearGain
public import Visibility.ModelSpace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L)
    {s d b ε : ℝ} (v : SBM L → L → ℝ)

theorem nearby_open (hs : 0 < s) (hd : 0 < d) (hb : 0 < b)
    (hu : ∀ i j, s*M.kernel i j < b) : ∀ᶠ N in 𝓝 M, M.Nearby N s s b d := by
  have hp : ∀ᶠ N in 𝓝 M, ∀ i, (1-d)*M.prior.weight i ≤ N.prior.weight i := by
    apply eventually_all.mpr
    intro i
    exact ((prior_cont i).continuousAt.eventually_const_lt
      (show (1-d)*M.prior.weight i < M.prior.weight i by
        linarith [mul_pos hd (M.full i)])).mono fun _ h => h.le
  have hk : ∀ᶠ N in 𝓝 M, ∀ i j, s*N.kernel i j ≤ b ∧ (1-d)*(s*M.kernel i j) ≤ s*N.kernel i j ∧
      s*N.kernel i j ≤ s*M.kernel i j + d*b := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hc : Tendsto (fun N : SBM L => s*N.kernel i j) (𝓝 M) (𝓝 (s*M.kernel i j)) :=
      (kernel_cont i j).continuousAt.const_mul _
    have he := hc.eventually_const_lt (show (1-d)*(s*M.kernel i j) < s*M.kernel i j by
      linarith [mul_pos hd (mul_pos hs (M.positive i j))])
    filter_upwards [hc.eventually_lt_const (hu i j),he,
      hc.eventually_lt_const (lt_add_of_pos_right (s*M.kernel i j) (mul_pos hd hb))]
      with N h₁ h₂ h₃ using ⟨h₁.le,h₂.le,h₃.le⟩
  filter_upwards [hp,hk] with N hp hk
  exact ⟨hp,fun i j => (hu i j).le,fun i j => (hk i j).1,fun i j => (hk i j).2.1,
    fun i j => (hk i j).2.2⟩

theorem local_invisible (hs : 0 < s) (hv : ∀ i, Continuous (fun N => v N i))
    (hz : energy (v M) (M.rightLaw s).val = 0) (hε : 0 < ε) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 M, ∀ X : Score z.1, z.2.gain s (v z.2) X ≤ ε := by
  classical
  obtain ⟨B,hB,hf⟩ := bounded (v M)
  obtain ⟨u,hu,hu'⟩ := M.bound
  let b := s*u+1
  have hb : 0 < b := by unfold b; positivity
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨D,hD,h⟩ := M.sparse_invisible (v M) hs (s := fun _ => s) tendsto_const_nhds hz h₀
  let C := 24*B*D*b + 2*B
  have hc : 0 < C := by unfold C; positivity
  let d := min 1 (ε/3/C)
  have hd : d ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (div_pos h₀ hc),min_le_left _ _⟩
  have he : C*d ≤ ε/3 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  have hu'' (i j) : s*M.kernel i j < b :=
    (mul_le_mul_of_nonneg_left (hu' i j) hs.le).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hw : ∀ᶠ N in 𝓝 M, ∀ a, |v N a - v M a| ≤ ε/3 := by
    apply eventually_all.mpr
    intro a
    have h' : Tendsto (fun N => v N a) (𝓝 M) (𝓝 (v M a)) := (hv a).continuousAt
    simpa only [Real.dist_eq] using ((Metric.tendsto_nhds.mp h') _ h₀).mono
      (fun _ he => he.le)
  filter_upwards [tendsto_fst.eventually h,tendsto_fst.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*b))),
    tendsto_snd.eventually (M.nearby_open hs hd.1 hb hu''),tendsto_snd.eventually hw]
    with z hn hs' hN htest X
  have hn' : 0 < (z.1:ℝ) := (show 0 < 4*b by positivity).trans_le hs'
  have hr : 4*(b/z.1) ≤ 1 := by rw [← mul_div_assoc,div_le_one hn']; exact hs'
  exact (M.nearby_gain z.2 hs hs hb hd hn' hr hN hB.le hf htest h₀.le hn X).trans
    (by unfold C at he; linarith)

/-- Uniformity on any compact family of models with the indicated
direction invisible for the right extremal posterior law. -/
theorem compact_invisible {K : Set (SBM L)} (hK : IsCompact K) (hs : 0 < s)
    (hv : ∀ i, Continuous (fun N => v N i))
    (hz : ∀ N ∈ K, energy (v N) (N.rightLaw s).val = 0) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ∈ K, ∀ X : Score n, N.gain s (v N) X ≤ ε := by
  have h : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K,
      ∀ X : Score z.1, z.2.gain s (v z.2) X ≤ ε := by
    rw [hK.prod_nhdsSet_eq_biSup, eventually_iSup]
    intro N
    rw [eventually_iSup]
    exact fun hN => N.local_invisible v hs hv (hz N hN) hε
  exact h.curry.mono fun _ hn => hn.self_of_nhdsSet

end SBM
end Visibility

module
public import Visibility.GroupsTransfer
public import Visibility.TailsUnique
public import Visibility.TailsAt
public import Visibility.TailsGain
public import Visibility.TailsRefine

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! What is used about the best laws of fixed networks: tail bounds and the
information of one more layer. -/

set_option linter.unusedSectionVars false

namespace Route
open MarkFlow Marks Tails Side ReplicaMetric
universe u v w
variable {L : Type u} [Fintype L]

/-- All best laws of networks that are almost complete at density `T` are close to
`a` on the given functions, up to density `s`. -/
def Close (N : SBM L) (T : ℝ) (a : N.Domain) (s : ℝ) (Φ : Finset C(Msg L,ℝ)) (ε η : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄ (hx : 0 < x), x ≤ s → ∀ {Y : Type v} {Z : Type w} [Fintype Y] [Fintype Z]
    (W : Side L Y) (E : Side L Z), W.Below N a (T-x) →
    (T-x)*N.pair N.top a-W.average N.top.val ≤ η → Thin E η →
    ∀ b : N.Domain, (W.append E).Best N hx.le b → ∀ f ∈ Φ,
      |Visibility.Star.eval f b.val-Visibility.Star.eval f a.val| < ε

theorem thin_iso {Y Z : Type*} [Fintype Y] [Fintype Z] {E : Side L Y} {V : Side L Z} (e : E.Iso V)
    {s : ℝ} (h : Thin E s) : Thin V s :=
  ⟨fun u => (e.cost_eq u).symm.trans_le (h.1 u),fun g u => by
    rw [← e.test_eq]
    exact h.2 g u⟩

theorem average_iso {Y Z : Type*} [Fintype Y] [Fintype Z] {E : Side L Y} {V : Side L Z}
    (e : E.Iso V) (μ : Law L) : E.average μ = V.average μ := by
  unfold Side.average
  simp only [e.cost_eq]

theorem close_exists [Nonempty L] {N : SBM L} {T : ℝ} {a : N.Domain}
    (h : N.NearUnique.{u,0} T a) {s : ℝ} (hs : s < T) (Φ : Finset C(Msg L,ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ Close.{u,v,w} N T a s Φ ε η := by
  classical
  induction Φ using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun x hx _ Y Z _ _ W E _ _ _ b _ f hf => by simp at hf⟩
  | insert f Φ _ ih =>
    obtain ⟨η₁,hη₁,h₁⟩ := ih
    obtain ⟨η₂,hη₂,h₂⟩ := h s hs f ε hε
    refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
    intro x hx hxs Y Z _ _ W E hW hl hE b hb g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · refine h₂ hx hxs (numbered W) (numbered E) (Below.iso (numbered_iso W).symm hW) ?_
        (thin_iso (numbered_iso E) (hE.mono (min_le_right _ _))) b
          (((numbered_iso W).prod (numbered_iso E)).best hb)
      rw [← average_iso (numbered_iso W)]
      exact hl.trans (min_le_right _ _)
    · exact h₁ hx hxs W E hW (hl.trans (min_le_left _ _)) (hE.mono (min_le_left _ _)) b hb g hg

section use
variable {N : SBM L} {T : ℝ} {a : N.Domain} {s : ℝ} {Φ : Finset C(Msg L,ℝ)} {ε η : ℝ}
  (h : Close.{u,v,w} N T a s Φ ε η) {x : ℝ} (hx : 0 < x) (hxs : x ≤ s)
  {Y : Type v} {Z : Type w} [Fintype Y] [Fintype Z] {W : Side L Y}
  (hW : W.Below N a (T-x)) (hl : (T-x)*N.pair N.top a-W.average N.top.val ≤ η)
  [DecidableEq L]

include h hx hxs hW hl

/-- Upper tails of the empirical law of the posteriors. -/
theorem Close.tail {E : Side L Z} (hE : Thin E η) {f : C(Msg L,ℝ)} (hf : f ∈ Φ)
    (hs : Supported f) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (W.append E).fullEval N (n := n) x (hit fun P =>
        Visibility.Star.eval f a.val+ε ≤ Visibility.Star.eval f (SBM.emp P)) ≤
          Real.exp (-(c*n)) :=
  (W.append E).convex_tail N hx f hs _ fun b hb hm => by
    have := (abs_lt.mp (h hx hxs W E hW hl hE b ⟨hb,hm⟩ f hf)).2
    linarith

/-- The information of one more layer is at most the one of the law `a`. -/
theorem Close.gain_upper {H : Side L Z} {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1)
    {Z' : Type w} [Fintype Z'] {H' : Side L Z'} (e : (gate H hv).Iso H')
    (hE : Thin (gate H hv) η) (hH : costTest H ∈ Φ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], W.extra (gate H hv) N x n ≤ (H.average a.val+ε)*v*n := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn
  obtain ⟨b,hb⟩ := (W.append (gate H hv)).best_exists N hx.le
  have h₁ := W.peak_loss (gate H hv) hb
  rw [gate_average] at h₁
  have h₀ := (abs_lt.mp (h hx hxs W H' hW hl (thin_iso e hE) b
    (((Iso.refl W).prod e).best hb) _ hH)).2
  change H.average b.val-H.average a.val < ε at h₀
  have h₂ : (W.append (gate H hv)).peak N hx.le-W.peak N hx.le < (H.average a.val+ε)*v := by
    have := mul_lt_mul_of_pos_left (show H.average b.val < H.average a.val+ε by linarith) hv.1
    linarith
  filter_upwards [(W.extra_tends N (gate H hv) hx).eventually_lt_const h₂,hp] with n hn hn₀ _
  exact ((div_lt_iff₀ hn₀).mp hn).le

/-- The information of one more layer is at least the one of the law `a`. -/
theorem Close.gain_lower {E : Side L Z} (hE : Thin E η) {Z' : Type*} [Fintype Z'] {H : Side L Z'}
    {v : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1) (hH : costTest H ∈ Φ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (H.average a.val-ε)*v*n ≤ (W.append E).extra (gate H hv) N x n ∧
        H.average a.val-ε ≤ ((W.append E).append (gate H hv)).fullEval N (n := n) x
          (fun P => H.average (SBM.emp P)) := by
  let V := W.append E
  obtain ⟨b₀,hb₀⟩ := V.best_exists N hx.le
  have h₁ := V.peak_gain (gate H hv) hb₀
  rw [gate_average] at h₁
  have h₀ := (abs_lt.mp (h hx hxs W E hW hl hE b₀ hb₀ _ hH)).1
  change -ε < H.average b₀.val-H.average a.val at h₀
  have h₂ : (H.average a.val-ε)*v < (V.append (gate H hv)).peak N hx.le-V.peak N hx.le := by
    have := mul_lt_mul_of_pos_left (show H.average a.val-ε < H.average b₀.val by linarith) hv.1
    linarith
  obtain ⟨_,b,_,hb,hw⟩ := N.two_sided_bound
  filter_upwards [(V.extra_tends N (gate H hv) hx).eventually_const_lt h₂,
    SBM.small_eventually hx hb] with n hn hs _
  have h₃ : (H.average a.val-ε)*v*n ≤ V.extra (gate H hv) N x n :=
    ((lt_div_iff₀ hs.1).mp hn).le
  refine ⟨h₃,?_⟩
  have h₄ := h₃.trans (V.extra_upper N (gate H hv) hs.2 fun a i => (hw a i).2)
  have h₅ : (V.append (gate H hv)).fullEval N (n := n) x
      (fun P => (gate H hv).average (SBM.emp P)) =
      v*(V.append (gate H hv)).fullEval N (n := n) x (fun P => H.average (SBM.emp P)) := by
    unfold Side.fullEval Pin.condition
    simp only [gate_average,expect_mul_left]
  rw [h₅] at h₄
  have h₆ : 0 < (n:ℝ)*v := mul_pos hs.1 hv.1
  refine le_of_mul_le_mul_left ?_ h₆
  linarith

end use

end Route
end Visibility

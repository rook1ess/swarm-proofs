module
public import Visibility.ContiguousChannel
public import Visibility.Quotient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    {M N : SBM L} {U V : SBM C} {t s u v ρ c : ℝ}

theorem graph_full (M : SBM L) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ g, 0 < (M.law n t).weight g := by
  obtain ⟨d,b,hd,hb,hu⟩ := M.two_sided_bound
  filter_upwards [small_eventually ht hb] with n hn g
  change 0 < (M.iid n).expect (fun x => (M.channel t x).weight g)
  apply expect_pos
  intro x
  rw [M.law_product]
  exact product_pos (M.inside hd hu hn.2.pos (hn.2.bound le_rfl) x) g

omit [DecidableEq C] in
theorem Shift.mutual (h : N.Shift s M t ρ c) (k : V.Shift v U u ρ c)
    (hc : Contiguous (observe V v) (observe N s)) :
    Mutual (observe M t) (observe U u) := by
  have hp : Pushes (observe N s) (NoiseFloor.channel ρ c) (observe M t) := h.output
  have hq : Pushes (observe V v) (NoiseFloor.channel ρ c) (observe U u) := k.output
  have hr := reverse_channel hc hp (Q := observe U u)
    (fun _ _ ha hz => k.floor ha hz)
  exact fun A => ⟨hr A,hc.channel hp hq A⟩

omit [DecidableEq C] in
theorem Shift.kl (h : N.Shift s M t ρ c) (k : V.Shift v U u ρ c)
    (hc : BoundedKL (observe N s) (observe V v)) :
    BoundedKL (observe M t) (observe U u) := by
  obtain ⟨B,hB,hh⟩ := hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h.output,k.output,M.graph_full h.target,U.graph_full k.target,hh]
    with n he hf hm hu hn
  refine ⟨hm,hu,?_⟩
  change Pin.KL (M.law n t) (U.law n u) ≤ B
  rw [← he,← hf]
  refine (Pin.kl_output hn.1 hn.2.1 (NoiseFloor.channel ρ c n) ?_ ?_).trans hn.2.2
  · change ∀ g, 0 < ((N.law n s).output _).weight g
    rw [he]; exact hm
  · change ∀ g, 0 < ((V.law n v).output _).weight g
    rw [hf]; exact hu

theorem Shift.quotient (h : N.Shift s M t ρ c) (π : Grouping L C) :
    (N.quotient π).Shift s (M.quotient π) t ρ c := by
  have hh : N.coarsePrior π = M.coarsePrior π := by
    apply weights_ext
    intro a
    simp only [coarsePrior,part,h.prior]
  have hw (a) : N.within π a = M.within π a := by
    apply weights_ext
    intro x
    simp only [within,part,hh,h.prior]
  refine ⟨h.retained,h.extra,h.source,h.target,hh,fun i j => ?_⟩
  change t*((M.within π i).expect fun a => (M.within π j).expect fun b => M.kernel a b) =
    ρ*(s*((N.within π i).expect fun a => (N.within π j).expect fun b => N.kernel a b))+c
  rw [hw,hw,← expect_mul_left (M.within π i)]
  simp_rw [← expect_mul_left (M.within π j) t,h.kernel]
  simp only [expect_add,expect_const,expect_mul_left]

theorem Shift.information (h : N.Shift s M t ρ c) (π : Grouping L C)
    (hc : BoundedKL (observe N s) (observe (N.quotient π) s)) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) :=
  ⟨h.kl (h.quotient π) hc,h.mutual (h.quotient π) hc.contiguous⟩

end SBM
end Visibility
